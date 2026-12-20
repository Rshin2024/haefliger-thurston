import HigherRealBarSubstitution
import HigherRealStages

/-! A BCH stage with the actual arbitrary-arity jet support ideals.
Only the support radius and the two cutoff exponents vary by stage. -/

noncomputable section
namespace HaefligerThurston.Evaluation.Slots.Arity.Precision
open Polynomial Hopf
attribute [local instance] Slots.coeffRing

structure Level (P : Precision) where
  s : ℝ
  a : ℕ
  N : ℕ
  inside : P.base ≤ s
  positive : 1 ≤ a
  low : a ≤ P.d
  high : N ≤ P.H

namespace Level
variable {P : Precision} (L : P.Level) (ι : Type) [Fintype ι] [DecidableEq ι]

abbrev Lie (j : ℕ) := Jet ι j L.s L.a L.N
abbrev law (j : ℕ) : AssociativeOn (terms P.H) (L.Lie ι j) :=
  assoc ι L.positive ((bch P.H).down L.high)
abbrev G (j : ℕ) := Exp (terms P.H) (L.Lie ι j) (L.law ι j)
def stage (j : ℕ) : Stage (terms P.H) (L.Lie ι j) (L.G ι j) := Exp.stage (L.law ι j)

variable {ι} {j r t : ℕ}

def pack (x : L.G ι j) : Vector ι j := packed ι j L.s L.a L.N x.log

lemma ext {x y : L.G ι j} (h : Close X L.N (L.pack x) (L.pack y)) : x=y := by
  have he : x.log = y.log := Poly.polynomial_injective (S ι j L.s) h
  exact congrArg Exp.mk he

lemma pack_product (x y : L.G ι j) :
    Close X L.N (L.pack (x*y)) (merge (Poly.poly (D ι j)) 1 (terms P.H) (L.pack x) (L.pack y)) :=
  Poly.polynomial_law (S ι j L.s) x.log y.log _

def lieSend (x : Fin j → P.Arg ι r) : L.Lie ι j →ₗ⁅ℚ⁆ L.Lie ι r :=
  (sub L.s (P.vars x)).lift (S ι j L.s) (S ι r L.s) L.a L.N

def send (x : Fin j → P.Arg ι r) : L.G ι j →* L.G ι r :=
  (L.stage ι j).map (L.stage ι r) (L.lieSend x)

lemma log_send (x : Fin j → P.Arg ι r) (v : L.G ι j) :
    (L.send x v).log = L.lieSend x v.log := rfl

lemma change_support (x : Fin j → P.Arg ι r) (s : ℝ) :
    (sub s (P.vars x)).ext.hom = (φ x).hom := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [Poly.Sub.ext_C,φ_C]
    unfold sub
    rfl
  · rw [Poly.Sub.ext_X,φ_X]

lemma spec (x : Fin j → P.Arg ι r) (v : L.G ι j) :
    Close X L.N (L.pack (L.send x v)) ((φ x).hom ∘ L.pack v) := by
  rw [pack,pack,log_send,←change_support x L.s,lieSend]
  exact (sub L.s (P.vars x)).lift_spec (S ι j L.s) (S ι r L.s) v.log

lemma compose (x : Fin j → P.Arg ι r) (y : Fin t → P.Arg ι j) :
    (L.send x).comp (L.send y) = L.send (replace x ∘ y) := by
  apply MonoidHom.ext
  intro v
  rw [MonoidHom.comp_apply]
  apply L.ext
  intro i
  exact (L.spec x (L.send y v) i).trans
    ((φ_cong x (L.spec y v i)).trans (((φ_comp x y (L.pack v i)).weaken L.high).trans
      (L.spec (replace x ∘ y) v i).symm))

structure Later (L M : P.Level) : Prop where
  support : L.s < M.s
  lower : M.a ≤ L.a
  upper : M.N ≤ L.N

variable {L} {M : P.Level} (h : L.Later M)

namespace Later

def lieStep (h : L.Later M) (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℕ) :
    L.Lie ι j →ₗ⁅ℚ⁆ M.Lie ι j :=
  transition ι j (P.pos.le.trans L.inside) h.support h.lower h.upper

def step (h : L.Later M) (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℕ) :
    L.G ι j →* M.G ι j :=
  (L.stage ι j).map (M.stage ι j) (h.lieStep ι j)

lemma log_step (h : L.Later M) (x : L.G ι j) : (h.step ι j x).log = h.lieStep ι j x.log :=
  rfl

lemma spec (h : L.Later M) (x : L.G ι j) :
    Close X M.N (M.pack (h.step ι j x)) (L.pack x) := by
  rw [pack,pack,log_step,lieStep,transition]
  exact Poly.projected (S ι j M.s) (S ι j L.s)
    ((Width.system ι).jcollar (Fin j × ι) (P.pos.le.trans L.inside) h.support).sub
    h.lower h.upper x.log

lemma natural (h : L.Later M) (x : Fin j → P.Arg ι r) :
    (M.send x).comp (h.step ι j) = (h.step ι r).comp (L.send x) := by
  apply MonoidHom.ext
  intro v
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply]
  apply M.ext
  intro i
  exact (M.spec x _ i).trans ((φ_cong x (h.spec v i)).trans
    (((L.spec x v i).weaken h.upper).symm.trans (h.spec (L.send x v) i).symm))

end Later
end Level
end HaefligerThurston.Evaluation.Slots.Arity.Precision
