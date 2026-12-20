import Peak.WBase
import Disproof.RGeo
import Disproof.RScale

/-! Equally weighted dyadic layers and a uniform grid inside each layer. -/
noncomputable section
namespace Peak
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

private lemma sr_long {m : ℕ} (hm : 0 < (m : ℝ)) {q x : ℝ} (hq : 0 ≤ q)
    (hqm : q * |x| ≤ (m : ℝ)) : |srMean m q x| * (q * |x|) ≤ 8 := by
  let b := q * x / (m : ℝ)
  have hb : |b| = q * |x| / (m : ℝ) := by
    unfold b
    rw [abs_div, abs_mul, abs_of_nonneg hq, abs_of_pos hm]
  have hs : |b| ≤ 1 := by
    rw [hb, div_le_iff₀ hm, one_mul]
    exact hqm
  have h := HTNegative.r_cos_avg_bound m (q*x) b hs
  rw [hb] at h
  have e (j : Fin m) : srFreq q j * x = q*x + (j.val : ℝ) * b := by
    unfold srFreq b
    ring
  simp only [srMean, avg, e, Fintype.card_fin, abs_div, abs_of_pos hm]
  rwa [div_mul_eq_mul_div, mul_div_assoc]

private lemma sr_band_le (n : ℕ) (k : Fin n) : band n k.val ≤ wh n ^ 11 := by
  have h : wh k.val ≤ wh n :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) k.isLt.le
  rw [band, pow_succ (wh n) 10]
  exact mul_le_mul_of_nonneg_left h (by unfold wh; positivity)

/-- The low bands are omitted. On the remaining bands the phase step is
small enough for geometric summation, and the bounds sum uniformly in y. -/
private lemma sr_tail (n m : ℕ) {C τ x y : ℝ} (hm : 0 < (m : ℝ))
    (hgrid : C * wh n ^ 11 ≤ (m : ℝ)) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hxy : |x| ≤ y) (hy : y ≤ C) (hx : τ*y ≤ |x|) :
    (∑ k : Fin n, if 1 ≤ band n k.val * y then |srMean m (band n k.val) x| else 0) ≤
      4 * (8 / τ) := by
  let f (k : Fin n) :=
    if 1 ≤ band n k.val * y then |srMean m (band n k.val) x| else 0
  have hy0 := (abs_nonneg x).trans hxy
  have hB : 1 ≤ 8 / τ := by rw [le_div_iff₀ ht]; linarith
  have hq (k : Fin n) : 0 ≤ band n k.val := by unfold band wh; positivity
  have hs (k : Fin n) : (2:ℝ)^k.val * (wh n ^ 10 * y) = band n k.val * y := by
    unfold band wh
    ring
  have hl (k : Fin n) : |f k| * (band n k.val * y) ≤ 8 / τ := by
    unfold f
    split
    · rw [abs_abs, le_div_iff₀ ht, mul_assoc]
      have hb : band n k.val * |x| ≤ (m : ℝ) := by
        rw [mul_comm]
        exact (mul_le_mul (hxy.trans hy) (sr_band_le n k) (hq k) (hy0.trans hy)).trans hgrid
      have h : band n k.val * y * τ ≤ band n k.val * |x| := by
        rw [mul_assoc, mul_comm y τ]
        exact mul_le_mul_of_nonneg_left hx (hq k)
      exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (sr_long hm (hq k) hb)
    · rw [abs_zero, zero_mul]
      exact zero_le_one.trans hB
  refine (le_abs_self (∑ k, f k)).trans
    (HTNegative.r_lac_sum n (wh n ^ 10 * y) (8 / τ) (by unfold wh; positivity)
      hB f ?_ (fun k => by rw [hs]; exact hl k))
  intro k
  rw [hs]
  by_cases H : 1 ≤ band n k.val * y
  · exact (le_mul_of_one_le_right (abs_nonneg _) H).trans
      ((hl k).trans (le_mul_of_one_le_right (zero_le_one.trans hB) H))
  · rw [show f k = 0 from ite_eq_right H, abs_zero]
    exact mul_nonneg (zero_le_one.trans hB) (mul_nonneg (hq k) hy0)

/-- The same finite radial grid works for all displacements in the
prescribed ball and all projections whose relative size is at least τ. -/
theorem radial_exists {C ε τ : ℝ} (hC : 1 ≤ C) (he : 0 < ε) (ht : 0 < τ) (ht' : τ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (ρ : Fin n → Ω → ℝ),
      (∀ k b, band n k.val ≤ ρ k b ∧ ρ k b ≤ 2 * band n k.val) ∧
      ∀ x y : ℝ, |x| ≤ y → y ≤ C → τ*y ≤ |x| →
        avg (fun k : Fin n => if 1 ≤ band n k.val * y then
          |avg (fun b => Real.cos (ρ k b * x))| else 0) ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (8 / τ) / ε)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨m, hm⟩ := exists_nat_gt (C * wh n ^ 11)
  have hm' : 0 < (m : ℝ) :=
    (mul_pos (zero_lt_one.trans_le hC) (by unfold wh; positivity)).trans hm
  have hm0 : 0 < m := by exact_mod_cast hm'
  let _ : NeZero m := ⟨hm0.ne'⟩
  refine ⟨Fin m, inferInstance, inferInstance, fun k b => srFreq (band n k.val) b, ?_, ?_⟩
  · intro k b
    exact srFreq_bounds (by unfold band wh; positivity) b
  · intro x y hxy hy hx
    rw [avg, Fintype.card_fin, div_le_iff₀ hn']
    apply (sr_tail n m hm' hm.le ht ht' hxy hy hx).trans
    rw [mul_comm ε]
    have h' : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
    exact (div_le_iff₀ he).mp (hN.le.trans h')

end Peak
