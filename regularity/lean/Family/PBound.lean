import Family.PBasis

namespace HTFamily.P
open Metric

/-- A common coordinate bound for values and first partials on the probe ball. -/
theorem probe_jbound {d : ℕ} {C R : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) {g : D d} (hg : ctrl C g)
    {x : E d} (hx : x ∈ closedBall (0 : E d) R) (a : Option (I d)) (j : I d) :
    |jet g x a j| ≤ C + R + 1 := by
  rw [← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le (jet g x a) j).trans ?_
  cases a with
  | none =>
    change ‖g x‖ ≤ C + R + 1
    have hdisp : ‖g x - x‖ ≤ C := (hg.1.size x).value
    have hx' : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hx
    calc
      ‖g x‖ = ‖g x - x + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖g x - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ C + R := add_le_add hdisp hx'
      _ ≤ C + R + 1 := le_add_of_nonneg_right zero_le_one
  | some i =>
    let L := fderiv ℝ (g : E d → E d) x
    have hL : ‖L‖ ≤ C + 1 := by
      have h := Critical.Calculus.positive_jet hg.1.regular (hg.1.size x) 1 le_rfl
        (Nat.succ_le_succ (Nat.zero_le d))
      rwa [norm_iteratedFDeriv_one, pow_one] at h
    have hb : ‖basis i‖ ≤ 1 := by simp [basis]
    change ‖L (basis i)‖ ≤ C + R + 1
    calc
      ‖L (basis i)‖ ≤ ‖L‖ * ‖basis i‖ := L.le_opNorm _
      _ ≤ (C + 1) * 1 :=
        mul_le_mul hL hb (norm_nonneg _) (add_nonneg (zero_le_one.trans hC) zero_le_one)
      _ = C + 1 := mul_one _
      _ ≤ C + R + 1 := add_le_add (le_add_of_nonneg_right (zero_le_one.trans hR)) le_rfl

end HTFamily.P
