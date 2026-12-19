import RankMatrices

/-!
# Exactness criterion after selecting a maximal minor

Block records the coordinate, derivative and Cartan equations on a
localized chain space. A Test records a finite matrix family for the orbit
of one representative modulo the lower pivot coordinates. Neither data
structure assumes any homological vanishing or separation conclusions.
-/
noncomputable section
namespace HaefligerThurston.Rank.Block
open HaefligerThurston.Interpolation
open Matrix MvPolynomial

variable {M I P Q : Type} [AddCommGroup M] [Module ℝ M]
    [Fintype I] [DecidableEq I] [Fintype P] [Fintype Q]
    (F : Block ℝ M I P Q)

structure Test (z : M) where
  J : Type
  n : Type
  V : Type
  [jfin : Fintype J]
  [jde : DecidableEq J]
  [nfin : Fintype n]
  [nde : DecidableEq n]
  [vadd : AddCommGroup V]
  [vmod : Module ℝ V]
  g : Slots J I n
  commute : ∀ i j : Option J, i ≠ j → ∀ x y, Commute (g i x) (g j y)
  lie : ∀ i x y, g i (x*y-y*x) = g i x * g i y - g i y * g i x
  transpose : ∀ i x, g i xᵀ = (g i x)ᵀ
  fixed : ∀ s : Finset J, Anchored (fun x => g none x + block (family g) s x)
  moving : ∀ s : Finset J, MovingTensors (block (family g) s)
  embed : M →ₗ[ℝ] V
  evaluate : Matrix n n (MvPolynomial J ℝ) →ₗ[ℝ] V
  initial : embed z = evaluate 1
  kernel : ∀ v, embed v = 0 → v ∈ discarded F.C
  compatible : ∀ X a v T, embed v = evaluate T →
       embed (F.row_action X a v) = evaluate (current (family g) X a * T)

attribute [local instance] Test.jfin Test.jde Test.nfin Test.nde Test.vadd Test.vmod

/-- All cycles are boundaries under the indicated matrix and Weyl conditions.
This conclusion is in one chain degree after localization. -/
theorem exact_of_tensors (test : ∀ z ∈ F.Z, Nonempty (F.Test z)) : F.Z ≤ F.B := by
  apply F.exact_of_separation
  intro z hz
  obtain ⟨D⟩ := test z hz
  have sep := tensor_interpolation D.g (Fintype.card P : ℝ) (Nat.cast_nonneg _)
    D.commute D.lie D.transpose D.fixed D.moving
  exact F.transfer z D.g sep D.embed D.evaluate D.initial D.kernel D.compatible
end HaefligerThurston.Rank.Block
