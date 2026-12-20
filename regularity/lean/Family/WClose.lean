import Family.WCloseInterface
import Family.CMatProof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Uniform pointwise variation of scalar and tensor waves on the probe net. -/
noncomputable section
namespace HTFamily
namespace WClose

variable {d n : ℕ} {x : E d} {r β a L C K : ℝ} {G : Grid d n}

private lemma hit_sum (hG : GridData x r β a L G) (v : E d) {b : ℝ} (hb : 0 ≤ b) :
    (∑ j, if G.bump j v = 0 then 0 else b) ≤ b := by
  by_cases h : ∃ j, G.bump j v ≠ 0
  · obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hk
      have hz : G.bump k v = 0 := by
        by_contra hn
        exact Set.disjoint_left.mp (hG.sep hk) (subset_tsupport _ hn) (subset_tsupport _ hj)
      simp [hz]
    · simp
  · push Not at h
    simpa [h] using hb

/-- Only cells hit at one of the two points can contribute to the difference. -/
private lemma two_hits (hG : GridData x r β a L G) (v w : E d)
    {b : ℝ} (hb : 0 ≤ b) (p q : Cell d n → ℝ)
    (off : ∀ j, G.bump j v = 0 → G.bump j w = 0 → p j = q j)
    (hd : ∀ j, |p j - q j| ≤ b) :
    |∑ j, p j - ∑ j, q j| ≤ 2 * b := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, ((if G.bump j v = 0 then 0 else b) +
              (if G.bump j w = 0 then 0 else b)) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hv : G.bump j v = 0
      · by_cases hw : G.bump j w = 0
        · simp [hv, hw, off j hv hw]
        · simpa [hv, hw] using hd j
      · by_cases hw : G.bump j w = 0
        · simpa [hv, hw] using hd j
        · simpa [hv, hw] using (hd j).trans (le_add_of_nonneg_right hb)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, two_mul b]
      exact add_le_add (hit_sum hG v hb) (hit_sum hG w hb)

private lemma prod_diff (a b c d : ℝ) :
    |a*b - c*d| ≤ |a-c| * |b| + |c| * |b-d| := by
  rw [show a*b - c*d = (a-c)*b + c*(b-d) by ring]
  simpa only [abs_mul] using abs_add_le ((a-c)*b) (c*(b-d))

private lemma wh_one (n : ℕ) : 1 ≤ wh n :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

private lemma step_scale {v w : E d} (h : dist v w ≤ (wh n ^ 12)⁻¹) :
    wh n ^ 11 * dist v w ≤ (wh n)⁻¹ := by
  have hp := zero_lt_one.trans_le (wh_one n)
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hp.le 11)).trans_eq ?_
  rw [show (12:ℕ) = 11+1 by decide, pow_succ (wh n) 11, mul_inv_rev, mul_left_comm,
    mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), mul_one]

private lemma bump_diff (hG : GridData x r β a L G) (hL : 1 ≤ L)
    {v w : E d} (h : dist v w ≤ (wh n ^ 12)⁻¹) (j : Cell d n) :
    |G.bump j v - G.bump j w| ≤ L * (wh n)⁻¹ := by
  have hm : |G.bump j v - G.bump j w| ≤ L * wh n ^ 8 * dist v w := by
    rw [← Real.norm_eq_abs, dist_eq_norm]
    exact (convex_univ (𝕜 := ℝ) (E := E d)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hG.reg j).differentiable (by simp) y) (fun y _ => hG.deriv j y)
      (Set.mem_univ w) (Set.mem_univ v)
  rw [mul_assoc] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left (?_ : wh n ^ 8 * dist v w ≤ _) (zero_le_one.trans hL))
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (wh_one n) (by decide : 8 ≤ 11))
    dist_nonneg).trans (step_scale h)

private lemma eval_bound (t : Tone d) (i : Fin 2) (y : E d) : |t.eval i y| ≤ 1 := by
  unfold Tone.eval
  split
  · exact Real.abs_cos_le_one _
  · simp

private lemma eval_diff {t : Tone d} (ht : Valid n t) (i : Fin 2)
    {v w : E d} (h : dist v w ≤ (wh n ^ 12)⁻¹) :
    |t.eval i v - t.eval i w| ≤ 4 * (wh n)⁻¹ := by
  have hp := zero_lt_one.trans_le (wh_one n)
  by_cases he : i = t.color
  · simp only [Tone.eval, ite_eq_left he]
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    have hρ := (pow_nonneg hp.le 10).trans ht.low
    rw [add_sub_add_right_eq_sub, ← mul_sub, ← inner_sub_right, abs_mul, abs_of_nonneg hρ]
    have hi : |inner ℝ t.θ (v - w)| ≤ dist v w := by
      simpa only [ht.unit, one_mul, dist_eq_norm] using abs_real_inner_le_norm t.θ (v-w)
    refine (mul_le_mul ht.high hi (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (step_scale h) (by norm_num)
  · simp only [Tone.eval, ite_eq_right he, sub_self, abs_zero]
    positivity

private def cellVal (G : Grid d n) (j : Cell d n) (t : Tone d) (i : Fin 2) (v : E d) : ℝ :=
  G.amp * G.bump j v * t.eval i v

private lemma cell_bound (hG : GridData x r β a L G) (ha : 0 < a)
    (j : Cell d n) (t : Tone d) (i : Fin 2) (v : E d) :
    |cellVal G j t i v| ≤ a := by
  rw [cellVal, hG.amp, abs_mul, abs_mul, abs_of_pos ha]
  exact (mul_le_of_le_one_right (mul_nonneg ha.le (abs_nonneg _)) (eval_bound _ _ _)).trans
    (mul_le_of_le_one_right ha.le (hG.le j v))

private lemma cell_diff (hG : GridData x r β a L G) (ha : 0 < a) (hL : 1 ≤ L)
    (j : Cell d n) {t : Tone d} (ht : Valid n t) (i : Fin 2)
    {v w : E d} (h : dist v w ≤ (wh n ^ 12)⁻¹) :
    |cellVal G j t i v - cellVal G j t i w| ≤ a * (L+4) * (wh n)⁻¹ := by
  rw [cellVal, cellVal, hG.amp, mul_assoc, mul_assoc a (G.bump j w), ← mul_sub,
    abs_mul, abs_of_pos ha, mul_assoc a (L+4)]
  apply mul_le_mul_of_nonneg_left _ ha.le
  refine (prod_diff _ _ _ _).trans ?_
  rw [add_mul]
  exact add_le_add
    ((mul_le_of_le_one_right (abs_nonneg _) (eval_bound _ _ _)).trans (bump_diff hG hL h j))
    ((mul_le_of_le_one_left (abs_nonneg _) (hG.le _ _)).trans (eval_diff ht i h))

private lemma tensor_eq (G : Grid d n) (z : Cell d n → Tone d) (i : Fin 2)
    (f : D d) (y : E d) (l : Ind d) :
    G.tensor z i f y l = ∑ j, cellVal G j (z j) i (f y) *
        ampT (fderiv ℝ (f : E d → E d) y) (z j).θ l := by
  unfold Grid.tensor ampT jac cellVal
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma tensor_cell_diff (hG : GridData x r β a L G) (ha : 0 < a) (hL : 1 ≤ L)
    (hm : MatCost d C K) (hk : 1 ≤ K)
    (j : Cell d n) {t : Tone d} (ht : Valid n t) (i : Fin 2) (l : Ind d)
    {v w : E d} (h : dist v w ≤ (wh n ^ 12)⁻¹)
    {A B : Matrix d} (hA : MatOK C A) (hB : MatOK C B) (hd : ‖A - B‖ ≤ (wh n ^ 6)⁻¹) :
    |cellVal G j t i v * ampT A t.θ l - cellVal G j t i w * ampT B t.θ l| ≤
        (a * (L+4) * K + a * K) * (wh n)⁻¹ := by
  have hp := zero_lt_one.trans_le (wh_one n)
  have hK := zero_le_one.trans hk
  have h1 : |ampT A t.θ l| ≤ K := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ l).trans (hm.amp _ _ hA ht.unit)
  have h2 : |ampT A t.θ l - ampT B t.θ l| ≤ K * (wh n)⁻¹ := by
    rw [← Real.norm_eq_abs]
    refine (norm_le_pi_norm (ampT A t.θ - ampT B t.θ) l).trans ?_
    refine (hm.acl A B _ hA hB ht.unit).trans (mul_le_mul_of_nonneg_left (hd.trans ?_) hK)
    apply inv_anti₀ hp
    simpa only [pow_one] using pow_le_pow_right₀ (wh_one n) (by decide : 1 ≤ 6)
  refine (prod_diff _ _ _ _).trans ?_
  have h1' := mul_le_mul (cell_diff hG ha hL j ht i h) h1 (abs_nonneg _) (by positivity)
  have h2' := mul_le_mul (cell_bound hG ha j t i w) h2 (abs_nonneg _) ha.le
  exact (add_le_add h1' h2').trans_eq (by ring)

end WClose

open WClose in
theorem wave_close {d : ℕ} [NeZero d] (hm : MatCosts d) : WaveClose d := by
  intro C a L hC ha hL
  obtain ⟨K, hk, hm⟩ := hm C hC
  let W := a * (L + 4)
  let T := a * (L + 4) * K + a * K
  let b := max 1 (max (2 * W) (2 * T))
  have hb : 1 ≤ b := le_max_left _ _
  have hW : 2 * W ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hT : 2 * T ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨b, hb, ?_⟩
  intro x r β n G hG z hz f g hf hg y h hD
  have hp := zero_lt_one.trans_le (wh_one n)
  have h0 := (inv_pos.mpr hp).le
  have hb0 := mul_nonneg (zero_le_one.trans hb) h0
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hW h0)
    rw [mul_assoc (2 : ℝ) W]
    apply two_hits hG (f y) (g y) (by unfold W; positivity)
    · intro j hf' hg'
      simp [hf', hg']
    · intro j
      exact cell_diff hG ha hL j (hz j) 0 h
  · intro i
    apply (pi_norm_le_iff_of_nonneg hb0).mpr
    intro l
    rw [Pi.sub_apply, Real.norm_eq_abs, tensor_eq, tensor_eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hT h0)
    rw [mul_assoc (2 : ℝ) T]
    apply two_hits hG (f y) (g y) (by unfold T; positivity)
    · intro j hf' hg'
      simp [cellVal, hf', hg']
    · intro j
      exact tensor_cell_diff hG ha hL hm hk j (hz j) i l h (hf.matOK y) (hg.matOK y) hD

end HTFamily
