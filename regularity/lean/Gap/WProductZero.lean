import Gap.WCore

/-! # The empty product of the scalar estimates

At dimension zero the coordinate transform is the identity and the single
empty low-frequency word accounts for the full integral. -/

noncomputable section
namespace Gap.W
open MeasureTheory

variable {δ e : ℝ} (S : ScalarData δ e)

private lemma integral_zero_dim (f : X 0 → ℝ) : (∫ x, f x) = f 0 := by
  have hv : (volume : Measure (X 0)) = Measure.dirac (0 : X 0) :=
    Measure.volume_pi_eq_dirac (α := fun _ : Fin 0 => ℝ) 0
  rw [hv, integral_dirac]

private lemma trf_zero_dim (f : X 0 → ℝ) (x : X 0) : trf S 0 f x = f x := by
  simp only [trf, Fintype.sum_unique, Fintype.prod_empty, one_mul]
  exact congrArg f (Subsingleton.elim _ _)

theorem product_bounds_zero : ProductBounds S 0 := by
  constructor
  · intro f _ _
    simp only [trf_zero_dim, le_refl]
  · intro f _ _
    simp [integral_zero_dim, trf_zero_dim, vv]

end Gap.W
