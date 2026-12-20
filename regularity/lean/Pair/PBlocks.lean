import Pair.PBlockDefs
import Pair.PFormLaws
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Uniform bounds and stability of the scalar read under actor and mask changes. -/
noncomputable section
namespace HTPair.P
open Filter Metric

variable {d : Shape} {n : ℕ}

private theorem pulse_zero {G : Grid d n} (z : Cell d n → Tone d) (i : Fin d.p)
    {g : D d} (W : Mask d) {y : E d} {q : Cell d n} (hb : G.bump q (g y) = 0) :
    G.pulse q (z q) i g W y = 0 := by
  simp [Grid.pulse, hb]

private theorem block_active {G : Grid d n} {x : E d} {r β a L : ℝ}
    (hG : GridData x r β a L G) (z : Cell d n → Tone d) (i : Fin d.p)
    (g : D d) (W : Mask d) (y : E d) :
    ∃ q, G.read z i g W y = G.pulse q (z q) i g W y ∧
      ∀ j, j ≠ q → G.pulse j (z j) i g W y = 0 := by
  have one : ∃ q, ∀ j, j ≠ q → G.bump j (g y) = 0 := by
    by_cases active : ∃ q, G.bump q (g y) ≠ 0
    · obtain ⟨q, hq⟩ := active
      refine ⟨q, fun j hne => ?_⟩
      by_contra hj
      exact Set.disjoint_left.mp (hG.sep hne) (subset_tsupport _ hj) (subset_tsupport _ hq)
    · push Not at active
      exact ⟨fun _ => 0, fun j _ => active j⟩
  obtain ⟨q, hq⟩ := one
  have zero (j) (hj : j ≠ q) : G.pulse j (z j) i g W y = 0 :=
    pulse_zero z i W (hq j hj)
  refine ⟨q, ?_, zero⟩
  unfold Grid.read
  exact Finset.sum_eq_single_of_mem q (Finset.mem_univ _) fun j _ hj => zero j hj

private theorem tone_abs (t : Tone d) (i : Fin d.p) (v : E d) :
    |t.eval i v| ≤ 1 := by
  unfold Tone.eval
  split
  · exact Real.abs_cos_le_one _
  · simp

private theorem block_small (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A * (wh n)⁻¹ ≤ ε := by
  have hw : Tendsto wh atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hw.eventually (eventually_ge_atTop (A / ε))] with n hn
  have hp : 0 < wh n := by unfold wh; positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hp, mul_comm]
  exact (div_le_iff₀ he).mp hn

private theorem block_eval {d : Shape} {n : ℕ} {t : Tone d} (ht : Valid n t)
    (i : Fin d.p) {v w : E d} (h : wh n ^ 11 * dist v w ≤ (wh n)⁻¹) :
    |t.eval i v - t.eval i w| ≤ 4 * (wh n)⁻¹ := by
  have hp : 0 < wh n := by unfold wh; positivity
  by_cases hi : i = t.color
  · simp only [Tone.eval, ite_eq_left hi]
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    have hρ := (pow_nonneg hp.le 10).trans ht.low
    rw [add_sub_add_right_eq_sub, ← mul_sub, ← inner_sub_right, abs_mul, abs_of_nonneg hρ]
    have inner_le : |inner ℝ t.θ (v - w)| ≤ dist v w := by
      simpa only [ht.unit, one_mul, dist_eq_norm] using abs_real_inner_le_norm t.θ (v-w)
    refine (mul_le_mul ht.high inner_le (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  · simp only [Tone.eval, ite_eq_right hi, sub_self, abs_zero]
    positivity

/-- At most one nonzero bump contributes, independently of the grid size. -/
theorem block_bound (d : Shape) : BlockBound d := by
  intro a C ha _hC
  refine ⟨max 1 (a*C), le_max_left _ _, ?_⟩
  intro n J G x r β L hG g W hg hW z _hz i y
  obtain ⟨q, eq, _⟩ := block_active hG z i g W y
  rw [eq]
  constructor
  · unfold Grid.pulse
    rw [Real.norm_eq_abs, hG.amp, abs_mul, abs_mul, abs_mul, abs_of_pos ha]
    refine le_trans ?_ (le_max_right _ _)
    refine mul_le_mul ?_ (hW.bound (z q).band y (z q).q) (abs_nonneg _) ha.le
    exact (mul_le_of_le_one_right (mul_nonneg ha.le (abs_nonneg _)) (tone_abs _ _ _)).trans
      (mul_le_of_le_one_right ha.le (hG.le q _))
  · intro hy
    apply pulse_zero
    by_contra hb
    have hyx : dist (g y) x ≤ r := mem_closedBall.mp (hG.loc q (subset_tsupport _ hb))
    have hmove : dist y (g y) ≤ C := by
      rw [dist_comm, dist_eq_norm]
      exact (hg.1.size y).value
    have hdist := (dist_triangle y (g y) x).trans (add_le_add hmove hyx)
    have hnorm := dist_triangle y x 0
    rw [dist_zero_right, dist_zero_right] at hnorm
    unfold core at hy
    linarith

private theorem pulse_perturb {a C δ b b' e e' w w' : ℝ}
    (ha : 0 < a) (hb' : |b'| ≤ 1) (he : |e| ≤ 1) (he' : |e'| ≤ 1) (hw : |w| ≤ C)
    (hbb : |b-b'| ≤ δ) (hee : |e-e'| ≤ δ) (hww : |w-w'| ≤ δ) :
    |a*b*e*w - a*b'*e'*w'| ≤ a * (δ*C + δ*C + δ) := by
  have hδ := (abs_nonneg _).trans hbb
  have h₁ : |(b-b')*e*w| ≤ δ*C := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) he).trans hbb)
      hw (abs_nonneg _) hδ
  have h₂ : |b'*(e-e')*w| ≤ δ*C := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hb').trans hee)
      hw (abs_nonneg _) hδ
  have h₃ : |b'*e'*(w-w')| ≤ δ := by
    rw [abs_mul, abs_mul]
    have hbe : |b'| * |e'| ≤ 1 := (mul_le_of_le_one_right (abs_nonneg _) he').trans hb'
    exact (mul_le_of_le_one_left (abs_nonneg _) hbe).trans hww
  rw [show a*b*e*w - a*b'*e'*w' =
      a*((b-b')*e*w + b'*(e-e')*w + b'*e'*(w-w')) by ring,
    abs_mul, abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) ha.le

/-- Two cell errors suffice even when the active cell changes. The mask is read
at the original point and the same frequency for each cell. -/
theorem block_close (d : Shape) : BlockClose d := by
  intro x r β a L C J ε _hr _hβ ha hL hC hε
  have haC : 0 < a * (C+C+1) := mul_pos ha (by linarith only [hC])
  let δ := (ε/2) / (a * (C+C+1))
  have hδ : 0 < δ := div_pos (half_pos hε) haC
  have budget : a * (δ*C + δ*C + δ) = ε/2 := by
    rw [show a * (δ*C + δ*C + δ) = δ * (a * (C+C+1)) by ring]
    exact div_mul_cancel₀ _ haC.ne'
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [block_small L hδ, block_small 4 hδ] with n smallL small4
  intro G hG g g' W W' _hg _hg' hW _hW' hgg hww z hz i y hy
  have hyR : y ∈ closedBall (0:E d) (radius x r C) := by
    refine mem_closedBall.mpr ((mem_closedBall.mp hy).trans ?_)
    unfold core radius
    linarith only [hC]
  have h1 : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hp := zero_lt_one.trans_le h1
  have hs : wh n ^ 11 * dist (g y) (g' y) ≤ (wh n)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left (hgg y hyR).1 (pow_nonneg hp.le 11)).trans_eq ?_
    rw [pow_succ (wh n) 11, mul_inv_rev, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), mul_one]
  have per_cell (q : Cell d n) :
      ‖G.pulse q (z q) i g W y - G.pulse q (z q) i g' W' y‖ ≤ ε/2 := by
    have hb : |G.bump q (g y) - G.bump q (g' y)| ≤ δ := by
      apply (hG.bump_lip q _ _).trans
      rw [mul_assoc]
      apply le_trans _ smallL
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hL)
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ h1 (by decide : 8 ≤ 11)) dist_nonneg).trans hs
    unfold Grid.pulse
    rw [Real.norm_eq_abs, hG.amp]
    exact (pulse_perturb ha (hG.le q _) (tone_abs _ _ _) (tone_abs _ _ _)
      (hW.bound (z q).band y (z q).q) hb ((block_eval (hz q) i hs).trans small4)
      (hww _ (hz q).idx y hyR (z q).q)).trans_eq budget
  obtain ⟨q, eq, hq⟩ := block_active hG z i g W y
  obtain ⟨q', eq', hq'⟩ := block_active hG z i g' W' y
  rw [eq, eq']
  by_cases e : q = q'
  · subst q'
    exact (per_cell q).trans (half_le_self hε.le)
  · have h₁ := per_cell q
    have h₂ := per_cell q'
    rw [hq' q e, sub_zero] at h₁
    rw [hq q' (Ne.symm e), zero_sub, norm_neg] at h₂
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq (add_halves ε)))

end HTPair.P
