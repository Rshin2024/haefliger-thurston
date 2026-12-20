import Pair.SBase
import Orbit.SLac
import Orbit.WDyad

/-! Uniform decay of the transition loss and the reciprocal tail. -/
namespace HTPair.S
open Filter
open scoped Topology

theorem dyad {C B η : ℝ} (hC : 1 ≤ C) (hB : 0 ≤ B) (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (t : ℝ), 0 ≤ t → ∀ f : Fin n → ℝ,
      (∀ k, |f k| * (band n k.val * t) ≤ B) →
      avg (fun k : Fin n => C * HTOrbit.bandLoss n k.val t +
        (if 1 ≤ band n k.val * t then |f k| else 0)) ≤ η := by
  obtain ⟨ε, hε, hbound⟩ := HTOrbit.bandLoss_bound
  have htail : Tendsto (fun n : ℕ => 4 * B / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => C * ε n + 4 * B / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hε.const_mul C).add htail
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually (ge_mem_nhds he)] with n hn h
  intro t ht f hf
  have h₁ : avg (fun k : Fin n => HTOrbit.bandLoss n k.val t) ≤ ε n :=
    (hbound n).2 t ht
  have h₂ : avg (fun k : Fin n => if 1 ≤ band n k.val * t then |f k| else 0) ≤
      4 * B / (n : ℝ) := HTOrbit.S.lac hn hB ht f hf
  refine le_trans ?_ h
  rw [avg, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hC)) h₂

end HTPair.S
