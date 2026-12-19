import EvaluationSpecialize
/-!
# The external ODE input and the smooth action associated with a letter

Only smooth existence of the autonomous initial value problem on the
whole time axis is supplied. No dependence on external parameters or
derivative estimates is part of that input.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth
open scoped ContDiff
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} {s : ℝ}

def Existence (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (z : ℝ) (X : Field ι), X ∈ onBall ι 2 → Nonempty (Flow z X)

abbrev Transform (ι J : Type) [Fintype ι] := Data ι J → Equiv.Perm (Space ι)

def Regular (s : ℝ) (G : Transform ι J) :=
  ∀ p, ContDiff ℝ ∞ (G p) ∧ ContDiff ℝ ∞ (G p).symm ∧
    ∀ x : Space ι, 1+s*p.β.val < dist x 0 → G p x = x

omit [DecidableEq ι] in
theorem Regular.one (ι J : Type) [Fintype ι] (s : ℝ) : Regular s (1 : Transform ι J) :=
  fun _ => ⟨contDiff_id,contDiff_id,fun _ _ => rfl⟩

omit [DecidableEq ι] in
theorem Regular.inv {G : Transform ι J} (h : Regular s G) : Regular s G⁻¹ := by
  intro p
  refine ⟨(h p).2.1,(h p).1,fun x hx => ?_⟩
  exact (G p).symm_apply_eq.mpr ((h p).2.2 x hx).symm

omit [DecidableEq ι] in
theorem Regular.mul {G F : Transform ι J} (h : Regular s G) (k : Regular s F) : Regular s (G*F) := by
  intro p
  refine ⟨(h p).1.comp (k p).1,(k p).2.1.comp (h p).2.1,fun x hx => ?_⟩
  change G p (F p x) = x
  rw [(k p).2.2 x hx,(h p).2.2 x hx]

namespace Motion

def make (E : Existence ι) (hD : 0 < D) (X : Vec ι J) (hx : ∀ i, X i ∈ region ι J 1) :
    Motion ι J D where
  pos := hD
  X := X
  inside := hx
  path p := Classical.choice (E (p.t.val^D) ((atData p).hom ∘ X)
    (fun i => supported_box le_rfl (hx i) p))

def perm (Φ : Motion ι J D) : Transform ι J :=
  fun p => ((Φ.path p).diffeo (Φ.supported p) 1).toEquiv

theorem regular (Φ : Motion ι J D) (h : ∀ i, Φ.X i ∈ region ι J s) : Regular s Φ.perm := by
  intro p
  exact (Φ.path p).diffeo_regular (r:=1+s*p.β.val) (fun i => h i p) 1

def opposite {z : ℝ} {X : Field ι} (P : Flow z X) : Flow z (-X) where
  map := P.reverse.map
  regular := P.reverse.regular
  start := P.reverse.start
  velocity s x := by
    apply (P.reverse.velocity s x).congr_deriv
    have e (y : Space ι) : vector (-X) y = -vector X y := by
      simp only [vector,Pi.neg_apply,map_neg,neg_smul,Finset.sum_neg_distrib]
    rw [e];simp

def negative (Φ : Motion ι J D) : Motion ι J D where
  pos := Φ.pos
  X := -Φ.X
  inside i p x hx := by
    change -Smooth.value x ((Φ.X i).val p) = 0
    exact neg_eq_zero.mpr (Φ.inside i p x hx)
  path p := opposite (Φ.path p)

lemma neg_perm (Φ : Motion ι J D) : Φ.negative.perm = Φ.perm⁻¹ := by
  funext p; apply Equiv.ext; intro x; rfl

end Motion

lemma cancel_region {X : Vec ι J} (h : ∀ i, time ι J * X i ∈ region ι J s) :
    ∀ i, X i ∈ region ι J s := by
  intro i p x hx
  have he := h i p x hx
  change p.t.val * Smooth.value x ((X i).val p) = 0 at he
  exact (mul_eq_zero.mp he).resolve_left p.t.property.1.ne'

end HaefligerThurston.Evaluation
