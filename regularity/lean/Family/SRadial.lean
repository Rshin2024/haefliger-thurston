import Family.WBase
import Disproof.RGeo
import Disproof.RScale

/-! Equally weighted dyadic layers and a uniform grid inside each layer. -/
noncomputable section
namespace HTFamily
open Filter

private def srFreq {m : ℕ} (q : ℝ) (j : Fin m) : ℝ :=
  q + (j.val : ℝ) * (q / (m : ℝ))

private def srMean (m : ℕ) (q x : ℝ) : ℝ :=
  avg (fun j : Fin m => Real.cos (srFreq q j * x))

private lemma srFreq_bounds {m : ℕ} {q : ℝ} (hq : 0 ≤ q) (j : Fin m) :
    q ≤ srFreq q j ∧ srFreq q j ≤ 2 * q := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hj : (j.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast j.isLt.le
  unfold srFreq
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have h := mul_le_mul_of_nonneg_right hj (div_nonneg hq hm.le)
    rw [mul_div_cancel₀ _ hm.ne'] at h
    linarith

private lemma sr_short {m : ℕ} (hm : 0 < (m : ℝ)) {q x y : ℝ} (hq : 0 ≤ q)
    (hxy : |x| ≤ y) : |srMean m q x - srMean m q y| ≤ 4 * (q * y) := by
  have hy := (abs_nonneg x).trans hxy
  unfold srMean avg
  rw [Fintype.card_fin, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hm,
    div_le_iff₀ hm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb (j : Fin m) :
      |Real.cos (srFreq q j * x) - Real.cos (srFreq q j * y)| ≤ 4 * (q * y) := by
    have hj := srFreq_bounds hq j
    apply (Real.abs_cos_sub_cos_le _ _).trans
    rw [← mul_sub, abs_mul, abs_of_nonneg (hq.trans hj.1)]
    have h : |x - y| ≤ 2 * y := by
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hy]; linarith)
    exact (mul_le_mul hj.2 h (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)).trans ?_
  simp [mul_comm]

private lemma sr_long {m : ℕ} (hm : 0 < (m : ℝ)) {q x : ℝ} (hq : 0 ≤ q)
    (hqm : q ≤ m) (hx : |x| ≤ 1) : |srMean m q x| * (q * |x|) ≤ 8 := by
  let b := q * x / (m : ℝ)
  have hb : |b| = q * |x| / (m : ℝ) := by
    unfold b
    rw [abs_div, abs_mul, abs_of_nonneg hq, abs_of_pos hm]
  have hs : |b| ≤ 1 := by
    rw [hb, div_le_iff₀ hm, one_mul]
    exact (mul_le_of_le_one_right hq hx).trans hqm
  have h := HTNegative.r_cos_avg_bound m (q*x) b hs
  rw [hb] at h
  have e (j : Fin m) : srFreq q j * x = q*x + (j.val : ℝ) * b := by
    unfold srFreq b
    ring
  simp only [srMean, avg, e, Fintype.card_fin, abs_div, abs_of_pos hm]
  rwa [div_mul_eq_mul_div, mul_div_assoc]

private def srScale (n : ℕ) (l : Fin n) : ℝ := (2 : ℝ)^l.val * wh n ^ 10

private lemma srScale_bounds (n : ℕ) (l : Fin n) :
    wh n ^ 10 ≤ srScale n l ∧ srScale n l ≤ wh n ^ 11 := by
  have h : 0 ≤ wh n ^ 10 := by unfold wh; positivity
  have hp : (2:ℝ)^l.val ≤ wh n := pow_le_pow_right₀ (by norm_num) l.isLt.le
  unfold srScale
  refine ⟨le_mul_of_one_le_left h (one_le_pow₀ (by norm_num)), ?_⟩
  exact (mul_le_mul_of_nonneg_right hp h).trans_eq (by rw [pow_succ (wh n) 10, mul_comm])

private lemma sr_compare (n m : ℕ) (hm : 0 < (m : ℝ)) (hm' : wh n ^ 11 ≤ m)
    {τ x y : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1) (hxy : |x| ≤ y) (hy : y ≤ 1)
    (hx : τ*y ≤ |x|) :
    |∑ l : Fin n, (srMean m (srScale n l) x - srMean m (srScale n l) y)| ≤
      4 * (16/τ) := by
  have hy0 := (abs_nonneg x).trans hxy
  have hB : 4 ≤ 16/τ := by rw [le_div_iff₀ ht]; linarith
  have hq (l : Fin n) : 0 ≤ srScale n l :=
    (show 0 ≤ wh n ^ 10 by unfold wh; positivity).trans (srScale_bounds n l).1
  let f (l : Fin n) := srMean m (srScale n l) x - srMean m (srScale n l) y
  refine HTNegative.r_lac_sum n (wh n ^ 10 * y) (16/τ)
    (by unfold wh; positivity) (by linarith) f ?_ ?_
  · intro l
    rw [← mul_assoc (2 ^ l.val : ℝ) (wh n ^ 10) y]
    exact (sr_short hm (hq l) hxy).trans
      (mul_le_mul_of_nonneg_right hB (mul_nonneg (hq l) hy0))
  · intro l
    rw [← mul_assoc (2 ^ l.val : ℝ) (wh n ^ 10) y, le_div_iff₀ ht]
    have hu := (srScale_bounds n l).2.trans hm'
    have ha := sr_long hm (hq l) hu (hxy.trans hy)
    have hb := sr_long hm (hq l) hu (show |y| ≤ 1 by rwa [abs_of_nonneg hy0])
    rw [abs_of_nonneg hy0] at hb
    let q := srScale n l
    have h₁ : q*y*τ ≤ q*|x| :=
      (show q*y*τ = q*(τ*y) by ring).le.trans (mul_le_mul_of_nonneg_left hx (hq l))
    have h₂ : q*y*τ ≤ q*y := mul_le_of_le_one_right (mul_nonneg (hq l) hy0) ht'
    have h₃ := mul_le_mul_of_nonneg_right (abs_sub (srMean m q x) (srMean m q y))
      (mul_nonneg (mul_nonneg (hq l) hy0) ht.le)
    have h₄ := (mul_le_mul_of_nonneg_left h₁ (abs_nonneg (srMean m q x))).trans ha
    have h₅ := (mul_le_mul_of_nonneg_left h₂ (abs_nonneg (srMean m q y))).trans hb
    change |srMean m q x - srMean m q y| * (q*y) * τ ≤ 16
    rw [mul_assoc]
    apply h₃.trans
    rw [add_mul]
    exact (add_le_add h₄ h₅).trans_eq (by norm_num)

private lemma sr_prod {n m : ℕ} (x : ℝ) :
    avg (fun p : Fin n × Fin m => Real.cos (srFreq (srScale n p.1) p.2 * x)) =
      (∑ l : Fin n, srMean m (srScale n l) x) / (n : ℝ) := by
  unfold srMean avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div, Nat.cast_mul,
    Fintype.card_fin, Fintype.card_fin]
  ring

/-- A finite common radial sample whose averaged cosines at comparable
arguments are uniformly close. -/
theorem radial_exists {ε τ : ℝ} (he : 0 < ε) (ht : 0 < τ) (ht' : τ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (ρ : Ω → ℝ),
      (∀ i, wh n ^ 10 ≤ ρ i ∧ ρ i ≤ 4 * wh n ^ 11) ∧
      ∀ x y : ℝ, |x| ≤ y → y ≤ 1 → τ*y ≤ |x| →
        |avg (fun i => Real.cos (ρ i * x)) - avg (fun i => Real.cos (ρ i * y))| ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (16/τ) / ε)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  have hp : 0 < n := by omega
  let _ : NeZero n := ⟨hp.ne'⟩
  let m : ℕ := (2^n)^11
  have hmp : 0 < m := by unfold m; positivity
  let _ : NeZero m := ⟨hmp.ne'⟩
  have hm : 0 < (m : ℝ) := by exact_mod_cast hmp
  have hm' : wh n ^ 11 ≤ (m : ℝ) := by unfold m wh; push_cast; exact le_rfl
  refine ⟨Fin n × Fin m, inferInstance, inferInstance,
    fun p => srFreq (srScale n p.1) p.2, ?_, ?_⟩
  · intro p
    have hs := srScale_bounds n p.1
    have h0 : 0 ≤ wh n ^ 10 := by unfold wh; positivity
    have hr := srFreq_bounds (h0.trans hs.1) p.2
    exact ⟨hs.1.trans hr.1,
      hr.2.trans (mul_le_mul (by norm_num : (2:ℝ) ≤ 4) hs.2 (h0.trans hs.1) (by norm_num))⟩
  · intro x y hxy hy hx
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hp
    rw [sr_prod, sr_prod, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_pos hn', div_le_iff₀ hn']
    apply (sr_compare n m hm hm' ht ht' hxy hy hx).trans
    rw [mul_comm ε]
    have h' : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
    exact (div_le_iff₀ he).mp (hN.le.trans h')

end HTFamily

