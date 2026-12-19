import FactorLayerSum

/-!
# Tame higher-order estimate for the auxiliary transport

This time we estimate each auxiliary top derivative with an arbitrary
order-dependent constant. The lower-order cost is explicit. The sharp
coefficient is needed only on the final fragmented product.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry.Data
open MeasureTheory Set Metric Coordinates Partitions
open scoped ContDiff

variable {I : Type*} [Fintype I] [DecidableEq I] {a : Atlas (Space I)}
  {δ η ε : ℝ} {g : Space I → Space I} (b : Data a δ η ε g)
  {r : ℕ} {M : ℝ}

def directSum (r : ℕ) (x : Space I) :=
  ∑ i, ‖components I g r (b.T i x)‖

def coarse (M : ℝ) (r : ℕ) (x : Space I) := b.lower r x + M^r * b.directSum r x

lemma error_le (r : ℕ) (i : Fin a.m) (x : Space I) :
    2*(‖b.impArray r i x‖ + ‖b.expArray r i x‖) ≤ b.lower r x := by
  let F := fun j => 2*(‖b.impArray r j x‖ + ‖b.expArray r j x‖)
  have hn (j) : 0 ≤ F j := by unfold F; positivity
  apply (Finset.single_le_sum (f := F) (fun j _ => hn j) (Finset.mem_univ i)).trans
  exact le_mul_of_one_le_left (Finset.sum_nonneg fun j _ => hn j) (one_le_pow₀ (by norm_num))

lemma directSum_nn (r : ℕ) (x : Space I) : 0 ≤ b.directSum r x :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma coarse_nn (hm : 0 ≤ M) (r : ℕ) (x : Space I) : 0 ≤ b.coarse M r x :=
  add_nonneg (b.lower_nn r x) (mul_nonneg (pow_nonneg hm r) (b.directSum_nn ..))

lemma top_direct (hm : 0 ≤ M) (hd : ∀ i x, ‖fderiv ℝ (b.T i) x‖ ≤ M)
    (r : ℕ) (i : Fin a.m) (x : Space I) :
    ‖b.topArray r i x‖ ≤ M^r * b.directSum r x := by
  apply (Coordinates.pullback_bound b.smooth (r := r) (b.T i x)
    (fderiv ℝ (b.T i) x)).trans
  apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hd i x) _) _ (norm_nonneg _)
    (pow_nonneg hm _)
  exact Finset.single_le_sum (f := fun j => ‖components I g r (b.T j x)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

lemma coarse_step (hr : 1 < r) (he : ε ≤ 1/4) (hm : 0 ≤ M)
    (hd : ∀ i x, ‖fderiv ℝ (b.T i) x‖ ≤ M) (i : Fin a.m) (x : Space I) :
    ‖components I (b.Φ (i.val+1)) r x‖ ≤
      2 * ‖components I (b.Φ i.val) r x‖ + 4*b.coarse M r x := by
  have hε := b.εpos
  have hδ := b.δpos
  have hρ : a.ρ i (b.T i x) ≤ 1 :=
    (Finset.single_le_sum (f := fun j => a.ρ j (b.T i x)) (fun j _ => a.nonneg j _)
      (Finset.mem_univ i)).trans (a.total _)
  have h0 : (1+δ)*(a.ρ i (b.T i x)+4*ε) ≤ 4 := by
    have hh := a.nonneg i (b.T i x)
    exact (mul_le_mul (show 1+δ ≤ 2 by linarith [b.δsmall])
      (show a.ρ i (b.T i x)+4*ε ≤ 2 by linarith) (by positivity) (by norm_num)).trans_eq
      (by norm_num)
  unfold coarse
  linarith only [b.step_bound hr he i x, b.top_direct hm hd r i x,b.error_le r i x,
    b.lower_nn r x,mul_le_mul_of_nonneg_right h0 (norm_nonneg (b.topArray r i x)),
    mul_le_mul_of_nonneg_right (show 1+4*ε ≤ 2 by linarith)
      (norm_nonneg (components I (b.Φ i.val) r x))]

lemma coarse_product (hr : 1 < r) (he : ε ≤ 1/4) (hm : 0 ≤ M)
    (hd : ∀ i x, ‖fderiv ℝ (b.T i) x‖ ≤ M) (x : Space I) (j : ℕ) (hj : j ≤ a.m) :
    ‖components I (b.Φ j) r x‖ ≤ (4*3^j)*b.coarse M r x := by
  have hn := b.coarse_nn hm r x
  induction j with
  | zero => rw [b.initial_zero hr,norm_zero]; positivity
  | succ j ih =>
    have h1 : ‖components I (b.Φ (j+1)) r x‖ ≤
        2*‖components I (b.Φ j) r x‖ + 4*b.coarse M r x := b.coarse_step hr he hm hd ⟨j,hj⟩ x
    have h2 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 3)) hn
    rw [pow_succ]
    linarith only [h1,h2,ih (by omega)]

theorem auxiliary_pointwise (hr : 1 < r) (he : ε ≤ 1/4) (hm : 0 ≤ M)
    (hd : ∀ i x, ‖fderiv ℝ (b.T i) x‖ ≤ M) (i : Fin a.m) (x : Space I) :
    ‖components I (b.T i) r x‖ ≤ (10*3^a.m) * b.coarse M r x := by
  have h0 := b.Qtop_lower (Fin r → I) i x (components I (b.T i) r x)
  rw [b.imp_block hr] at h0
  have h1 := (norm_sub_le ((1+δ)⁻¹ • components I (b.Φ i.val) r x -
    a.ψ i.val (b.T i x) • b.topArray r i x) (b.impArray r i x)).trans
    (add_le_add (norm_sub_le ..) le_rfl)
  have h2 : ‖(1+δ)⁻¹ • components I (b.Φ i.val) r x‖ ≤
      ‖components I (b.Φ i.val) r x‖ := by
    have hδ := b.δpos
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (1+δ)⁻¹)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
      (le_add_of_nonneg_right hδ.le))
  have h3 : ‖a.ψ i.val (b.T i x) • b.topArray r i x‖ ≤ ‖b.topArray r i x‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (a.ψ_bounds ..)
  have h4 : ‖components I (b.Φ i.val) r x‖ ≤ 4*3^a.m*b.coarse M r x :=
    (b.coarse_product hr he hm hd x i.val i.isLt.le).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) i.isLt.le) (by norm_num)) (b.coarse_nn hm r x))
  have h5 : ‖b.topArray r i x‖ + ‖b.impArray r i x‖ ≤ b.coarse M r x := by
    unfold coarse
    linarith only [b.top_direct hm hd r i x,b.error_le r i x,norm_nonneg (b.expArray r i x),
      norm_nonneg (b.impArray r i x)]
  have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := a.m) (by norm_num : (1:ℝ) ≤ 3))
    (b.coarse_nn hm r x)
  linarith only [h0,h1,h2,h3,h4,h5,hh]

end HaefligerThurston.Factor.Geometry.Data
