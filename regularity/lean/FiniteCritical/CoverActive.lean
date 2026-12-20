import FiniteCritical.CoverActiveDefs
import FiniteCritical.CoverModulus

/-! One-ball Taylor controls for every active smoothing scale at a point.
The constants are independent of the kernel radius, the open set, the number
of cells and the continuity modulus of the input field. -/

namespace Critical.Cover
open Set Metric MeasureTheory Critical.Reproduce Critical.GridBuild Critical.Overlap
open scoped ContDiff ENNReal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X}
    {I : Type*} {O : Set X} {r M : ℕ} {K : ℝ}
    {P : Grid I O r M K} {f A : X → X} {x : X} {a : ℝ}

omit [BorelSpace X] in
theorem cost_pos (W : Kernel ν r) : 0 < cost W := by
  have h := zero_lt_one.trans_le W.one_le
  unfold cost
  positivity

private theorem scale_cost {n j : ℕ} (hj : j ≤ r)
    {C s d v u : ℝ} (hC : 0 ≤ C) (hs : 0 < s) (hd : 0 < d) (hv : 0 < v)
    (ha : 0 ≤ a) (hcomp : d ≤ 5*s) (hvol : u ≤ 10^n * v) :
    C * (s^j)⁻¹ / v * (2^(n+r) * (2*d)^r * a * u) ≤
      C * 5^r * 10^n * 2^(n+r) * 2^r * a * d^(r-j) := by
  have hp : (2*d)^r ≤ 2^r * (5^r * s^j * d^(r-j)) := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      d^r = d^j * d^(r-j) := by rw [← pow_add, Nat.add_sub_of_le hj]
      _ ≤ (5*s)^j * d^(r-j) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hcomp j) (by positivity)
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
            (by positivity)) (by positivity)
  calc
    _ ≤ C * (s^j)⁻¹ / v * (2^(n+r) * (2*d)^r * a * (10^n * v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol (by positivity)) (by positivity)
    _ ≤ C * (s^j)⁻¹ / v * (2^(n+r) * (2^r * (5^r * s^j * d^(r-j))) * a * (10^n * v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) ha)
        (by positivity)) (by positivity)
    _ = _ := by field_simp

variable [FiniteDimensional ℝ X] [Nontrivial X] [ν.IsAddHaarMeasure]

/-- Common conversion of a Taylor L¹ error into all local smoothed jet bounds. -/
theorem active_integral (W : Kernel ν r) (R : Regular P)
    (hf : Continuous f) (hA : ContDiff ℝ ∞ A)
    (hflat : ∀ z, iteratedFDeriv ℝ (r+1) A z = 0) (ha : 0 ≤ a)
    (hx : x ∈ O)
    (hwin : (∫ z in window O x, ‖f z - A z‖ ∂ν) ≤
      2^(Module.finrank ℝ X+r) * (2 * depth O x)^r * a * ν.real (window O x)) :
    ActiveBound P W f A x (cost W * a) := by
  intro q hq j hj
  have hs := P.positive q
  have hd := R.depth_pos x hx
  have hv := ball_real_pos ν x hs
  have hc := (hf.sub hA.continuous).norm
  have hint : IntegrableOn (fun z => ‖f z - A z‖) (window O x) ν :=
    (hc.continuousOn.integrableOn_compact
      (isCompact_closedBall x (2*depth O x))).mono_set ball_subset_closedBall
  have hsub : ball x (P.side q) ⊆ window O x :=
    ball_subset_closedBall.trans (R.contains q x hq)
  have hsmall : (∫ z in ball x (P.side q), ‖f z - A z‖ ∂ν) ≤
      2^(Module.finrank ℝ X+r) * (2 * depth O x)^r * a * ν.real (window O x) := by
    refine le_trans (setIntegral_mono_set hint ?_ ?_) hwin
    · exact Filter.Eventually.of_forall fun _ => norm_nonneg _
    · exact Filter.Eventually.of_forall fun _ hy => hsub hy
  have he := W.sub hs hf hA.continuous
  rw [W.reproduce hs hA hflat] at he
  rw [← he]
  have hn : 0 ≤ W.C := zero_le_one.trans W.one_le
  refine (W.estimate hs (hf.sub hA.continuous) hj x).trans ?_
  exact (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans
    (scale_cost hj hn hs hd hv ha (R.upper q x ((P.membership x q).mp hq))
      (R.volume ν q x hq))


/-- Low top derivative on the Whitney window gives a common degree < r
polynomial for all smoothing pieces active at x. -/
theorem active_small (W : Kernel ν r) (R : Regular P) (hr : 0 < r)
    (hf : ContDiff ℝ r f) (ha : 0 ≤ a) (hx : x ∈ O)
    (hwin : (∫ z in window O x, ‖iteratedFDeriv ℝ r f z‖ ∂ν) ≤ a * ν.real (window O x)) :
    ∃ A : X → X, ContDiff ℝ ∞ A ∧ (∀ z, iteratedFDeriv ℝ r A z = 0) ∧
      ActiveBound P W f A x (cost W * a) := by
  have hd := R.depth_pos x hx
  obtain ⟨A,hA,hflat,hbound⟩ :=
    exists_taylor ν hr hf x (show 0 < 2 * depth O x by positivity) hwin
  exact ⟨A,hA,hflat,active_integral W R hf.continuous hA (higher_zero hflat) ha hx hbound⟩

/-- In the matching-jet case the same bounds use only the variation of the top
derivative on the window. -/
theorem active_modulus (W : Kernel ν r) (R : Regular P) (hr : 0 < r)
    (hf : ContDiff ℝ r f) (ha : 0 ≤ a) (hx : x ∈ O)
    (hwin : ∀ z ∈ window O x,
      ‖iteratedFDeriv ℝ r f z - iteratedFDeriv ℝ r f x‖ ≤ a) :
    ActiveBound P W f (polynomial f (r+1) x) x (cost W * a) := by
  refine active_integral W R hf.continuous (polynomial_smooth f _ _)
    (polynomial_flat f _ _) ha hx ?_
  have hd := R.depth_pos x hx
  refine (polynomial_modulus_integral ν hr hf hwin).trans ?_
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  apply mul_le_mul_of_nonneg_right _ ha
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

/-- Uniform small error at all sufficiently shallow points of this grid. -/
theorem active_matching (W : Kernel ν r) (R : Regular P) (hr : 0 < r)
    (hf : ContDiff ℝ r f) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ O, depth O x < δ →
      ∃ A : X → X, ContDiff ℝ ∞ A ∧
        (∀ j ≤ r, iteratedFDeriv ℝ j A x = iteratedFDeriv ℝ j f x) ∧
        ActiveBound P W f A x η := by
  have hp := cost_pos W
  have huc := (isCompact_closedBall (0:X) 2).uniformContinuousOn_of_continuous
    hf.continuous_iteratedFDeriv'.continuousOn
  obtain ⟨d,hd,hclose⟩ := Metric.uniformContinuousOn_iff.mp huc (η / cost W) (div_pos hη hp)
  refine ⟨min 1 d / 2, by positivity, ?_⟩
  intro y hy hδ
  refine ⟨polynomial f (r+1) y, polynomial_smooth f _ _, polynomial_matches hf y, ?_⟩
  have win (z : X) (hz : z ∈ window O y) :
      ‖iteratedFDeriv ℝ r f z - iteratedFDeriv ℝ r f y‖ ≤ η / cost W := by
    have hdist : dist z y < 2*depth O y := mem_ball.mp hz
    have hl : dist z y < min 1 d := by linarith
    have hy1 := mem_closedBall.mp (R.unit hy)
    have hy2 : y ∈ closedBall (0:X) 2 := mem_closedBall.mpr (by linarith)
    have hz2 : z ∈ closedBall (0:X) 2 := mem_closedBall.mpr
      (by linarith [dist_triangle z y 0, (lt_min_iff.mp hl).1])
    rw [← dist_eq_norm]
    exact (hclose z hz2 y hy2 (lt_min_iff.mp hl).2).le
  have result := active_modulus W R hr hf (div_pos hη hp).le hy win
  rwa [mul_div_cancel₀ η hp.ne'] at result

end Critical.Cover
