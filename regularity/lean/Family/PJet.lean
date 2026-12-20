import Family.PTaylor

/-! Uniform errors in a probe cell from sampled values and first derivatives. -/
noncomputable section
namespace HTFamily.P

variable {d : ℕ}

private lemma jet_expand (v : E d) : v = ∑ i : I d, v i • basis i := by
  have hv := (PiLp.basisFun 2 ℝ (I d)).sum_repr v
  simp only [PiLp.basisFun_repr, PiLp.basisFun_apply] at hv
  exact hv.symm

private lemma jet_coord_bound {v : E d} {η : ℝ} (h : ∀ i : I d, |v i| ≤ η) :
    ‖v‖ ≤ N d * η := by
  rw [jet_expand v]
  calc
    _ ≤ ∑ i : I d, ‖v i • basis i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : I d, η := Finset.sum_le_sum fun i _ => by
      simpa [norm_smul, basis, Real.norm_eq_abs] using h i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]

private lemma jet_linear_bound {L : Matrix d} {η : ℝ} (he : 0 ≤ η)
    (h : ∀ i : I d, ‖L (basis i)‖ ≤ N d * η) : ‖L‖ ≤ (N d)^2 * η := by
  refine L.opNorm_le_bound (mul_nonneg (sq_nonneg _) he) ?_
  intro v
  have hv : L v = ∑ i : I d, v i • L (basis i) := by
    simpa only [map_sum, map_smul] using congrArg L (jet_expand v)
  rw [hv]
  calc
    _ ≤ ∑ i : I d, ‖v i • L (basis i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : I d, ‖v‖ * (N d * η) := Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le v i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
      unfold N
      ring

/-- Two Taylor remainders and the sampled first jet control both errors on a cell. -/
theorem probe_est [NeZero d] {C η : ℝ} {g h : D d} (hg : ctrl C g) (hh : ctrl C h)
    (x y : E d) (he : 0 ≤ η)
    (close : ∀ a : Option (I d), ∀ j : I d, |jet g y a j - jet h y a j| ≤ η) :
    dist (g x) (h x) ≤ 2*C*dist x y ^ 2 + N d*η + (N d)^2*η*dist x y ∧
    ‖fderiv ℝ (g : E d → E d) x - fderiv ℝ (h : E d → E d) x‖ ≤
      2*C*dist x y + (N d)^2*η := by
  let L := fderiv ℝ (g : E d → E d) y - fderiv ℝ (h : E d → E d) y
  have hcol (i : I d) : ‖L (basis i)‖ ≤ N d * η :=
    jet_coord_bound (v := L (basis i)) (close (some i))
  have hL : ‖L‖ ≤ (N d)^2 * η := jet_linear_bound he hcol
  constructor
  · let R (f : D d) := f x - f y - fderiv ℝ (f : E d → E d) y (x - y)
    have hval : ‖g y - h y‖ ≤ N d * η :=
      jet_coord_bound (v := g y - h y) (close none)
    have hlin : ‖L (x - y)‖ ≤ (N d)^2 * η * dist x y := by
      rw [dist_eq_norm]
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    have hrem : ‖R g - R h‖ ≤ 2 * C * dist x y ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      exact (add_le_add (probe_taylor hg x y) (probe_taylor hh x y)).trans (le_of_eq (by ring))
    have split : g x - h x = R g - R h + (g y - h y) + L (x - y) := by
      dsimp only [R, L]
      rw [sub_apply]
      abel
    rw [dist_eq_norm (g x) (h x), split]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hrem hval)) hlin)
  · have split :
        fderiv ℝ (g : E d → E d) x - fderiv ℝ (h : E d → E d) x =
          (fderiv ℝ (g : E d → E d) x - fderiv ℝ (g : E d → E d) y) -
          (fderiv ℝ (h : E d → E d) x - fderiv ℝ (h : E d → E d) y) + L := by
      dsimp only [L]
      abel
    rw [split]
    refine (norm_add_le _ _).trans (add_le_add ?_ hL)
    refine (norm_sub_le _ _).trans ?_
    exact (add_le_add (probe_deriv hg x y) (probe_deriv hh x y)).trans (le_of_eq (by ring))

end HTFamily.P
