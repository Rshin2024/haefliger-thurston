import Peak.Base

/-! Unit coordinate projections for the skew-derivative comparison. -/
noncomputable section
namespace Peak

variable {d : Shape}

theorem r_coord (k : I d) : ∃ (j : I d) (f : Scalar d), ContDiff ℝ 1 f ∧
    (∀ y, ‖fderiv ℝ f y‖ ≤ 1) ∧ (∀ y, fderiv ℝ f y (basis j) = 1) ∧
    ∀ y, fderiv ℝ f y (basis k) = 0 := by
  have hn : 2 ≤ d.n := by
    have := d.hd
    have := d.lo
    omega
  obtain ⟨j,hj⟩ : ∃ j : I d, j ≠ k := by
    by_cases h : k.val = 0
    · exact ⟨⟨1, hn⟩, by intro e; have := congrArg Fin.val e; simp [h] at this⟩
    · exact ⟨⟨0, d.hn⟩, by intro e; exact h (congrArg Fin.val e).symm⟩
  let f : E d →L[ℝ] ℝ := EuclideanSpace.proj j
  refine ⟨j, f, f.contDiff, ?_, ?_, ?_⟩
  · intro y
    rw [f.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact PiLp.norm_apply_le v j
  · intro y
    rw [f.fderiv]
    change basis j j = 1
    simp [basis]
  · intro y
    rw [f.fderiv]
    change basis k j = 0
    simp [basis, EuclideanSpace.single, hj]

theorem r_unit_sum (q v : E d) (h : inner ℝ q v = 1) :
    ∑ k : I d, v k * q k = 1 := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using h

end Peak
