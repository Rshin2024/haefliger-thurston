import Orbit.WBase

/-! # Uniform separation of the cutoff and tone scales -/
noncomputable section
namespace HTOrbit.F
open Filter
open scoped Topology

variable {τ ε : ℝ}

theorem thresholds (K : ℝ) (hτ : 0 < τ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, K ≤ τ * wh n ^ 10 ∧ K ≤ ε * wh n ^ 2 := by
  have hlim : Tendsto wh atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hlim.eventually (eventually_ge_atTop (K/τ)),
    hlim.eventually (eventually_ge_atTop (K/ε))] with n hn hm
  have h1 : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  constructor
  · rw [mul_comm]
    exact (div_le_iff₀ hτ).mp (hn.trans (le_self_pow₀ h1 (by decide)))
  · rw [mul_comm]
    exact (div_le_iff₀ he).mp (hm.trans (le_self_pow₀ h1 (by decide)))

end HTOrbit.F

