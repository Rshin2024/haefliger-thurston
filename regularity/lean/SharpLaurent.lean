import SharpCriterion

/-!
# The actual Laurent Lie algebra of a support region

Elements are finite-support functions of an integer exponent. The bracket
is convolution in that exponent and the vector field bracket on inputs.
-/
namespace HaefligerThurston.Sharp
noncomputable section
open Finsupp HaefligerThurston.WeightedCE

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  {C : Chart ι A} {S T : Submodule ℚ (ι → A)}

def Laurent (_ : Region C S) := ℤ →₀ S

namespace Laurent
variable (s : Region C S)
instance : AddCommGroup (Laurent s) := inferInstanceAs (AddCommGroup (ℤ →₀ S))
instance : Module ℚ (Laurent s) := inferInstanceAs (Module ℚ (ℤ →₀ S))

def pure (i : ℤ) : S →ₗ[ℚ] Laurent s := Finsupp.lsingle i

lemma pure_injective (i : ℤ) : Function.Injective (pure s i) := single_injective i

lemma pure_eq_zero (i : ℤ) (x : S) : pure s i x = 0 ↔ x = 0 := single_eq_zero

@[elab_as_elim] theorem induction {P : Laurent s → Prop} (u : Laurent s)
    (zero : P 0) (add : ∀ u v, P u → P v → P (u+v)) (one : ∀ i x, P (pure s i x)) :
    P u :=
  Finsupp.induction_linear (motive := P) u zero add one

def internal : S →ₗ[ℚ] S →ₗ[ℚ] S :=
  LinearMap.mk₂ ℚ (fun x y => ⟨vfBracket C x y,s.mixed _ _ y.property⟩)
    (by intros;apply Subtype.ext;exact vf_lin_left C _ _ _)
    (by intros;apply Subtype.ext;exact vf_smul_left C _ _ _)
    (by intros;apply Subtype.ext;exact vf_lin_right C _ _ _)
    (by intros;apply Subtype.ext;exact vf_smul_right C _ _ _)

def bracket : Laurent s →ₗ[ℚ] Laurent s →ₗ[ℚ] Laurent s :=
  Finsupp.lsum ℚ fun i : ℤ =>
    LinearMap.flip (Finsupp.lsum ℚ (fun j : ℤ =>
      LinearMap.flip ((internal s).compr₂ (pure s (i+j)))))

lemma bracket_pure (i j : ℤ) (x y : S) :
    bracket s (pure s i x) (pure s j y) = pure s (i+j) (internal s x y) := by
  change bracket s (Finsupp.single i x) (Finsupp.single j y) = _
  unfold bracket
  erw [lsum_single,LinearMap.flip_apply,lsum_single,LinearMap.flip_apply,LinearMap.compr₂_apply]

lemma skew (x y : Laurent s) : bracket s x y = -bracket s y x := by
  induction x using induction s with
  | zero => simp
  | add _ _ h k => simp only [map_add,LinearMap.add_apply,h,k,neg_add]
  | one i x =>
    induction y using induction s with
    | zero => simp
    | add _ _ h k => simp only [map_add,LinearMap.add_apply,h,k,neg_add]
    | one j y =>
      rw [bracket_pure,bracket_pure,add_comm,←map_neg]
      apply congrArg (pure s _)
      exact Subtype.ext (anti C _ _)

lemma leibniz (x y z : Laurent s) :
    bracket s x (bracket s y z) =
      bracket s (bracket s x y) z + bracket s y (bracket s x z) := by
  induction x using induction s with
  | zero => simp
  | add _ _ h k => simp only [map_add,LinearMap.add_apply,h,k];abel
  | one i x =>
    induction y using induction s with
    | zero => simp
    | add _ _ h k => simp only [map_add,LinearMap.add_apply,h,k];abel
    | one j y =>
      induction z using induction s with
      | zero => simp
      | add _ _ h k => simp only [map_add,h,k];abel
      | one k z =>
        simp only [bracket_pure]
        rw [←add_assoc,←add_assoc j,add_comm j i,←map_add]
        apply congrArg (pure s _)
        exact Subtype.ext (eq_sub_iff_add_eq.mp (vf_jacobi C x y z)).symm

instance : LieRing (Laurent s) where
  bracket := fun x y => bracket s x y
  add_lie x y z := by rw [map_add];rfl
  lie_add x y z := map_add (bracket s x) y z
  lie_self x := by
    have he : (2:ℚ) • bracket s x x = 0 := by
      rw [two_smul];exact add_eq_zero_iff_eq_neg.mpr (skew s x x)
    exact (smul_eq_zero.mp he).resolve_left (by norm_num)
  leibniz_lie := fun x y z => leibniz s x y z

instance : LieAlgebra ℚ (Laurent s) where
  lie_smul t x y := map_smul (bracket s x) t y

lemma lie_pure (i j : ℤ) (x y : S) :
    ⁅pure s i x,pure s j y⁆ = pure s (i+j) (internal s x y) := bracket_pure s _ _ _ _

def grading : Grading (Laurent s) where
  G i := LinearMap.range (pure s i)
  coeff := Finsupp.lsum ℚ (fun i : ℤ => Finsupp.lsingle i ∘ₗ pure s i)
  single := by
    rintro i _ ⟨x,rfl⟩
    change (Finsupp.lsum ℚ (fun i : ℤ => Finsupp.lsingle i ∘ₗ pure s i)) (single i x) = _
    rw [lsum_single,LinearMap.comp_apply]; rfl
  bracket := by
    rintro i j _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact ⟨internal s x y,(lie_pure s i j x y).symm⟩

end Laurent
end
end HaefligerThurston.Sharp
