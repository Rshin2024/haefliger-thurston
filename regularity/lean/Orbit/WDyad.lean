import Orbit.WBase
import Peak.QDyad

/-! # Uniform control of the loss on transition bands -/

noncomputable section
namespace HTOrbit
open Filter
open scoped Topology

def bandLoss (n k : ℕ) (t : ℝ) : ℝ :=
  if band n k * t < 1 then 3 * (band n k * t)
  else if band n k * t ≤ (n:ℝ)+1 then 1 else 0

lemma bandLoss_nonneg (n k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ bandLoss n k t := by
  have hx : 0 ≤ band n k * t := by unfold band wh; positivity
  unfold bandLoss
  split
  · positivity
  · split <;> norm_num

private lemma bandLoss_le {n : ℕ} (hn : 0 < n) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    bandLoss n k t ≤ 3 * Peak.Q.cost n 2 (band n k * t) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx : 0 ≤ band n k * t := by unfold band wh; positivity
  unfold bandLoss
  split
  · rename_i h
    rw [Peak.Q.cost, ite_eq_left (by linarith : band n k * t ≤ 2*(n:ℝ)), min_eq_right h.le]
  · rename_i h
    split
    · rename_i hu
      rw [Peak.Q.cost, ite_eq_left (by linarith : band n k * t ≤ 2*(n:ℝ)),
        min_eq_left (le_of_not_gt h)]
      norm_num
    · exact mul_nonneg (by norm_num) (Peak.Q.cost_nonneg n 2 hx)

/-- A rate independent of the displacement, including displacement zero. -/
theorem bandLoss_bound :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, 0 ≤ ε n ∧
      ∀ t : ℝ, 0 ≤ t → avg (fun k : Fin n => bandLoss n k.val t) ≤ ε n := by
  refine ⟨fun n => 3 * Peak.Q.rate 2 n, ?_, ?_⟩
  · simpa only [mul_zero] using (Peak.Q.rate_zero 2).const_mul (3 : ℝ)
  intro n
  refine ⟨by unfold Peak.Q.rate; positivity, ?_⟩
  intro t ht
  by_cases hn : 0 < n
  · calc
      _ ≤ avg (fun k : Fin n => 3 * Peak.Q.cost n 2 (band n k.val * t)) :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun k _ => bandLoss_le hn k.val ht) (by positivity)
      _ = 3 * avg (fun k : Fin n => Peak.Q.cost n 2 (band n k.val * t)) := by
        rw [avg, avg, ← Finset.mul_sum, mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Peak.Q.cost_avg (n := n) (by norm_num : (0:ℝ) ≤ 2) ht hn) (by norm_num)
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    simp [avg, Peak.Q.rate]

theorem tendsto_succ_div_wh_sq :
    Tendsto (fun n : ℕ => ((n:ℝ)+1) / (wh n)^2) atTop (𝓝 0) := by
  have hw : Tendsto wh atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have hi : Tendsto (fun n => 1 / wh n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hw
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi ?_ ?_
  · intro n
    change 0 ≤ ((n:ℝ)+1) / (wh n)^2
    positivity
  · intro n
    have hp : 0 < wh n := by unfold wh; positivity
    have h : (n:ℝ)+1 ≤ wh n := by
      unfold wh
      exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
    calc
      _ ≤ wh n / (wh n)^2 := div_le_div_of_nonneg_right h (sq_nonneg _)
      _ = 1 / wh n := by field_simp

end HTOrbit
