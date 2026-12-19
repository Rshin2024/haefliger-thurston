import HigherRealTorusBandMap

/-! Actual periodic BCH groups, their substitutions, and the step maps. -/

noncomputable section
namespace HaefligerThurston.TorusJets
open Prefix.Phase Evaluation Hopf Polynomial
attribute [local instance] coeffRing

abbrev Labels (ι : Type) (j : ℕ) := Fin j × ι
abbrev CoeffAt (ι : Type) [Fintype ι] (j : ℕ) := Coeff ι (Labels ι j)
abbrev Vector (ι : Type) [Fintype ι] (j : ℕ) := ι → CoeffAt ι j

structure Precision where
  d : ℕ
  T : ℕ
  positive : 1 ≤ d
  precision : 0 < T

namespace Precision

def H (P : Precision) := P.d + P.T

structure Level (P : Precision) where
  a : ℕ
  N : ℕ
  pos : 1 ≤ a
  low : a ≤ P.d
  high : N ≤ P.H

def top (P : Precision) : P.Level := ⟨P.d,P.H,P.positive,le_rfl,le_rfl⟩

namespace Level
variable {P : Precision} (B : P.Level) {ι : Type} [Fintype ι] [DecidableEq ι]
  (b : Frame ι) {j r : ℕ}

abbrev Lie (j : ℕ) := Band b (Labels ι j) B.a B.N
abbrev assoc (j : ℕ) : AssociativeOn (Slots.terms P.H) (B.Lie b j) :=
  Encode.band_assoc (closed b _) B.pos ((Slots.bch P.H).down B.high)
abbrev G (j : ℕ) := Exp (Slots.terms P.H) (B.Lie b j) (B.assoc b j)
def stage (j : ℕ) : Stage (Slots.terms P.H) (B.Lie b j) (B.G b j) := Exp.stage (B.assoc b j)

variable {b}

def packed (x : B.G b j) : Vector ι j := pack b _ B.a B.N x.log

lemma ext {x y : B.G b j} (h : Close X B.N (B.packed x) (B.packed y)) : x = y :=
  congrArg Exp.mk (Encode.polynomial_injective (closed b _) h)

lemma product (x y : B.G b j) :
    Close X B.N (B.packed (x*y))
      (merge (PD ι (Labels ι j)) 1 (Slots.terms P.H) (B.packed x) (B.packed y)) :=
  Encode.polynomial_law (closed b _) x.log y.log _

def send {v : Labels ι j → CoeffAt ι r} (h : ∀ a, Per b (v a)) :
    B.G b j →* B.G b r :=
  (B.stage b j).map (B.stage b r) (Subst.lift h B.a B.N)

lemma send_spec {v : Labels ι j → CoeffAt ι r} (h : ∀ a, Per b (v a))
    (x : B.G b j) :
    Close X B.N (B.packed (B.send h x)) ((subst v).hom ∘ B.packed x) :=
  Subst.lift_spec h x.log

structure Later (B C : P.Level) : Prop where
  low : C.a ≤ B.a
  high : C.N ≤ B.N

lemma from_top : P.top.Later B := ⟨B.low,B.high⟩

namespace Later
variable {B C E : P.Level} (h : B.Later C)

def step (h : B.Later C) (b : Frame ι) (j : ℕ) : B.G b j →* C.G b j :=
  (B.stage b j).map (C.stage b j) (project b (Labels ι j) h.low h.high)

lemma spec (x : B.G b j) :
    Close X C.N (C.packed (h.step b j x)) (B.packed x) := pack_project h.low h.high x.log

lemma comp (g : C.Later E) (k : B.Later E) (b : Frame ι) (j : ℕ) :
    (g.step b j).comp (h.step b j) = k.step b j := by
  apply MonoidHom.ext
  intro x;apply E.ext;intro i
  exact (g.spec _ i).trans (((h.spec _ i).weaken g.high).trans (k.spec _ i).symm)

lemma natural {v : Labels ι j → CoeffAt ι r} (hv : ∀ a, Per b (v a)) :
    (C.send hv).comp (h.step b j) = (h.step b r).comp (B.send hv) := by
  apply MonoidHom.ext
  intro x;apply C.ext;intro i
  exact (C.send_spec hv _ i).trans ((subst_cong v (h.spec x i)).trans
    (((B.send_spec hv x i).weaken h.high).symm.trans (h.spec _ i).symm))

theorem kills {k : ℕ} (hk : WeightedCE.Kills (project b (Labels ι j) h.low h.high) k) :
    IntegralBar.Kills (h.step b j) k := by
  have : LieRing.IsNilpotent (B.Lie b j) := nilpotent _ _ B.pos
  have : LieRing.IsNilpotent (C.Lie b j) := nilpotent _ _ C.pos
  exact RationalCE.integral_kills (B.stage b j) (C.stage b j) (Dynkin.normalized _) hk

end Later
end Level
end Precision
end HaefligerThurston.TorusJets
