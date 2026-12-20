import Pair.WTarget
import Pair.WIntegrals

/-! Error estimates for uniform approximation on a common ball. -/
noncomputable section
namespace HTPair.WApprox
open Filter Metric MeasureTheory
open scoped Topology

lemma tendsto_zero {K : ℝ} (hK : 0 ≤ K) (f : ℕ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 0) ∧
      ∀ m, |f m - g m| ≤ K * ε) : Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  let ε := min 1 (δ / (2 * (K+1)))
  have he : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε : K * ε ≤ δ / 2 := by
    have hle : ε * (2 * (K+1)) ≤ δ :=
      (le_div_iff₀ (by positivity : 0 < 2 * (K+1))).mp (min_le_right _ _)
    linarith only [he, hle]
  obtain ⟨g,hg,hfg⟩ := h ε he (min_le_left _ _)
  filter_upwards [Metric.tendsto_nhds.mp hg (δ/2) (half_pos hd)] with m hm
  apply (dist_triangle (f m) (g m) 0).trans_lt
  rw [Real.dist_eq (f m) (g m)]
  linarith only [hm, hfg m, hε]

lemma prod_diff {B D c ε u v u' v' : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hu : |u| ≤ c * B) (hv : |v| ≤ c * D)
    (hu' : |u-u'| ≤ c * ε) (hv' : |v-v'| ≤ c * ε) :
    |u*v-u'*v'| ≤ c^2 * (B+D+1) * ε := by
  have hb : |u'| ≤ c * (B+1) := by
    calc
      |u'| = |u - (u - u')| := by rw [sub_sub_cancel]
      _ ≤ |u| + |u - u'| := abs_sub _ _
      _ ≤ c * B + c * ε := add_le_add hu hu'
      _ ≤ c * (B+1) := by rw [mul_add]; gcongr
  rw [show u*v-u'*v' = (u-u')*v + u'*(v-v') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hu' hv (abs_nonneg _) (mul_nonneg hc he))
    (mul_le_mul hb hv' (abs_nonneg _) (by positivity))).trans_eq (by ring)

variable {d : Shape}

lemma integral_diff {f g : Scalar d} (hf : Integrable f) (hg : Integrable g)
    {R ε K : ℝ} (hoff : ∀ y, R < ‖y‖ → f y = g y)
    (h : ∀ y, ‖y‖ ≤ R → |f y - g y| ≤ K * ε) :
    |(∫ y, f y) - ∫ y, g y| ≤ K * volume.real (closedBall (0 : E d) R) * ε := by
  have hs (y : E d) (hy : y ∉ closedBall (0 : E d) R) : f y - g y = 0 := by
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact sub_eq_zero.mpr (hoff y hy)
  rw [← integral_sub hf hg, ← setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    ← Real.norm_eq_abs, mul_right_comm K _ ε]
  apply norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
  intro y hy
  rw [Real.norm_eq_abs]
  exact h y (mem_closedBall_zero_iff.mp hy)

private lemma near_abs (n k : ℕ) (x y : E d) : |near n k x y| ≤ 1 := by
  unfold near band wh
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (sub_le_self _ (by positivity))

variable {x : E d} {n : ℕ} {G : Grid d n} {r β a L : ℝ}

lemma target_off (hG : GridData x r β a L G) (i j : Fin d.p)
    (g h : D d) (W V : Mask d) (y : E d) (hy : g y ∉ closedBall x r) :
    G.pointTarget i j g h W V y = 0 := by
  simp [Grid.pointTarget, hG.total_out _ hy, HTPair.W.avg_zero]

private lemma freq_integrable {P Q : E d → Freq d → ℝ}
    (hp : Continuous (Function.uncurry P)) (hq : Continuous (Function.uncurry Q))
    (y : E d) : Integrable (fun t => P y t * Q y t) (law d) := by
  have h : Continuous (fun t => P y t * Q y t) :=
    (hp.mul hq).comp (continuous_const.prodMk continuous_id)
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma target_diff (hG : GridData x r β a L G) (i j : Fin d.p)
    (g h : D d) {W V W' V' : Mask d} (y : E d)
    {B D ε : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (cw : ∀ k, k < n → Continuous (Function.uncurry (W k)))
    (cv : ∀ k, k < n → Continuous (Function.uncurry (V k)))
    (cw' : ∀ k, k < n → Continuous (Function.uncurry (W' k)))
    (cv' : ∀ k, k < n → Continuous (Function.uncurry (V' k)))
    (hw : ∀ k, k < n → ∀ q, |W k y q| ≤ B) (hv : ∀ k, k < n → ∀ q, |V k y q| ≤ D)
    (hw' : ∀ k, k < n → ∀ q, |W k y q - W' k y q| ≤ ε)
    (hv' : ∀ k, k < n → ∀ q, |V k y q - V' k y q| ≤ ε) :
    |G.pointTarget i j g h W V y - G.pointTarget i j g h W' V' y| ≤
      a^2 * (B+D+1) * ε := by
  by_cases hn : n = 0
  · subst n
    simp only [Grid.pointTarget, avg, Fintype.card_fin, Nat.cast_zero, div_zero,
      mul_zero, ite_self, sub_self, abs_zero]
    positivity
  let : NeZero n := ⟨hn⟩
  by_cases hne : i = j
  · simp only [Grid.pointTarget, ite_eq_left hne]
    have hden : 1 ≤ 2 * (d.p : ℝ) := by
      have hp : (2 : ℝ) ≤ d.p := by exact_mod_cast d.hp
      linarith
    rw [← mul_sub, abs_mul, hG.amp, abs_div, abs_of_pos (zero_lt_one.trans_le hden),
      abs_of_nonneg (sq_nonneg _), mul_assoc (a^2)]
    refine mul_le_mul (div_le_self (sq_nonneg a) hden) ?_ (abs_nonneg _) (sq_nonneg _)
    apply HTPair.W.avg_sub_le
    intro k
    have ht : |G.total (g y)^2 * near n k.val (g y) (h y)| ≤ 1 := by
      rw [abs_mul, abs_pow]
      exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (hG.total_abs_le _))
        (abs_nonneg _) (near_abs _ _ _ _)
    rw [← mul_sub, abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) ht).trans
    rw [← integral_sub (freq_integrable (cw _ k.isLt) (cv _ k.isLt) y)
      (freq_integrable (cw' _ k.isLt) (cv' _ k.isLt) y), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const
      (C := (B + D + 1) * ε) (Eventually.of_forall ?_)).trans_eq (by simp)
    intro q
    rw [Real.norm_eq_abs]
    simpa only [one_pow, one_mul] using prod_diff
      (u := W k.val y q) (u' := W' k.val y q) (v := V k.val y q) (v' := V' k.val y q)
      (D := D) (c := 1) zero_le_one hB he he'
      (by simpa using hw k.val k.isLt q) (by simpa using hv k.val k.isLt q)
      (by simpa using hw' k.val k.isLt q) (by simpa using hv' k.val k.isLt q)
  · simp only [Grid.pointTarget, ite_eq_right hne, sub_self, abs_zero]
    positivity

end HTPair.WApprox
