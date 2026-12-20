import Peak.WBase

/-! A clipped dyadic sum. A tie is permitted at scaled displacement
up to B n. Averaging min(1, scaled displacement) over those bands
costs at most (2 + 2 B) / √n. No count of logarithmic layers is needed. -/
noncomputable section
namespace Peak.Q
open Metric MeasureTheory Filter
open scoped Topology
variable {d : Shape} {n : ℕ}


def clipped (R x : ℝ) := min (2*x) (2*R) - min x (2*R)

lemma clipped_pos {R x : ℝ} (h : 0 ≤ x) : 0 ≤ clipped R x := by
  exact sub_nonneg.mpr (min_le_min_right _ (by linarith))

lemma clipped_eq {R x : ℝ} (h : 0 ≤ x) (hu : x ≤ R) :
    clipped R x = x := by
  rw [clipped, min_eq_left (by linarith : 2*x ≤ 2*R),
    min_eq_left (by linarith : x ≤ 2*R)]
  ring

lemma clipped_sum {R z : ℝ} (hR : 0 ≤ R) (hz : 0 ≤ z) (n : ℕ) :
    (∑ k : Fin n, clipped R (band n k.val * z)) ≤ 2*R := by
  rw [Fin.sum_univ_eq_sum_range (fun k => clipped R (band n k * z))]
  let f := fun k => min (band n k * z) (2*R)
  have eq (k : ℕ) : clipped R (band n k * z) = f (k+1) - f k := by
    have hk : 2 * (band n k * z) = band n (k+1)*z := by
      simp only [band, wh, pow_succ]
      ring
    rw [clipped, hk]
  simp_rw [eq]
  rw [Finset.sum_range_sub]
  have h : 0 ≤ f 0 := by unfold f band wh; positivity
  exact (sub_le_self _ h).trans (min_le_right _ _)

def cost (n : ℕ) (B x : ℝ) : ℝ :=
  if x ≤ B*n then min 1 x else 0

lemma cost_nonneg (n : ℕ) (B : ℝ) {x : ℝ} (h : 0 ≤ x) : 0 ≤ cost n B x := by
  unfold cost
  split
  · exact le_min zero_le_one h
  · exact le_rfl

lemma cost_clip {x : ℝ} (hx : 0 ≤ x) (hn : 0 < n) (B : ℝ) :
    cost n B x ≤ clipped (Real.sqrt n) x + clipped (B*n) x / Real.sqrt n := by
  have hp : 0 < Real.sqrt (n:ℝ) := by positivity
  by_cases h : x ≤ B*n
  · rw [cost, ite_eq_left h, clipped_eq hx h]
    rcases le_total x (Real.sqrt n) with he|he
    · rw [clipped_eq hx he]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right (div_nonneg hx hp.le))
    · exact (min_le_left _ _).trans ((one_le_div hp).mpr he |>.trans
        (le_add_of_nonneg_left (clipped_pos hx)))
  · rw [cost, ite_eq_right h]
    exact add_nonneg (clipped_pos hx) (div_nonneg (clipped_pos hx) hp.le)

def rate (B : ℝ) (n : ℕ) := (2+2*B) / Real.sqrt n

lemma rate_zero (B : ℝ) : Tendsto (rate B) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

lemma cost_avg {B z : ℝ} (hB : 0 ≤ B) (hz : 0 ≤ z) (hn : 0 < n) :
    avg (fun k : Fin n => cost n B (band n k.val * z)) ≤ rate B n := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hq := Real.sqrt_pos.mpr hn'
  rw [avg, Fintype.card_fin, div_le_iff₀ hn']
  calc
    _ ≤ ∑ k : Fin n, (clipped (Real.sqrt n) (band n k.val * z) +
        clipped (B*n) (band n k.val * z) / Real.sqrt n) :=
      Finset.sum_le_sum (fun k _ => cost_clip (by unfold band wh; positivity) hn B)
    _ ≤ 2*Real.sqrt n + 2*(B*n) / Real.sqrt n := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div]
      exact add_le_add (clipped_sum hq.le hz n)
        (div_le_div_of_nonneg_right (clipped_sum (by positivity) hz n) hq.le)
    _ = rate B n * n := by
      unfold rate
      field_simp
      nlinarith [Real.sq_sqrt hn'.le]

end Peak.Q
