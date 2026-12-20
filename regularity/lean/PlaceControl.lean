import PlaceMover

/-!
# The all-order estimate for compact address movers

The actual compact maps can use arbitrarily many elementary pulses.
The derivative cost on their working set is controlled directly by
the final rational formula, uniformly in that number.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid Shifts Set Metric Filter
open scoped ContDiff

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s K : ℝ} {z : ℝ × E} {w t : I → ℝ}

def charge (n : ℕ) (s : ℝ) := ((n+1).factorial:ℝ) * size s ^ (2*(n+1))

lemma charge_one (hs : 0 ≤ s) (n : ℕ) : 1 ≤ charge n s :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos (n+1))
    (one_le_pow₀ (size_one hs))

lemma charge_mono (hs : 0 ≤ s) {k n : ℕ} (h : k ≤ n) : charge k s ≤ charge n s := by
  unfold charge
  have hp := size_one hs
  exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le (Nat.succ_le_succ h)))
    (pow_le_pow_right₀ hp (by omega)) (zero_le_one.trans (one_le_pow₀ hp)) (Nat.cast_nonneg _)

lemma charge_moderate (hw : ∀ i, 0 ≤ w i) (ht : Moderate w t) (n : ℕ) :
    Moderate w (fun i => charge n (t i)) := by
  have he : Moderate w (fun i => size (t i)) := by
    have h := ((Moderate.const w (by norm_num : (0:ℝ) ≤ 2)).mul ht).add_one hw
    rw [add_comm] at h
    exact h
  exact (Moderate.const w (Nat.cast_nonneg (α:=ℝ) (n+1).factorial)).mul (he.pow _)

lemma mover_estimate (hs : 0 ≤ s) (hz : z ∈ work E K) (n : ℕ) :
    At (fderiv ℝ (act (mover E K s))) n z (charge n s) ∧
    At (fderiv ℝ (act (mover E K s)⁻¹)) n (act (mover E K s) z) (charge n s) := by
  have hx : |z.1| < 1 := (work_first hz).trans_lt (by norm_num)
  have hp := zero_lt_one.trans_le (travel_denom (abs_lt.mp hx).2 hs)
  constructor
  · intro k hk
    rw [norm_iteratedFDeriv_fderiv,((mover_local hs hz).iteratedFDeriv ℝ (k+1)).eq_of_nhds]
    exact product_travel hp (charge_one hs n)
      ((paired_derivatives hs hx k).1.trans (charge_mono hs hk))
  · intro k hk
    rw [norm_iteratedFDeriv_fderiv,((mover_local_inv hs hz).iteratedFDeriv ℝ (k+1)).eq_of_nhds,
      mover_on hs hz]
    have he : 0 < 1 + -s * (1 - travel s z.1) := by
      rw [travel_back_denom (abs_lt.mp hx).2 hs]
      exact inv_pos.mpr hp
    exact product_travel (z:=(travel s z.1,z.2)) he (charge_one hs n)
      ((paired_derivatives hs hx k).2.trans (charge_mono hs hk))

theorem mover_controlled (hw : ∀ i, 0 ≤ w i) (ht : Moderate w t) (K : ℝ) :
    Controlled w (work E K) (fun i => mover E K (t i)) := by
  intro n
  have h := charge_moderate hw ht n
  exact ⟨_,_,h,h,fun i _ hz => (mover_estimate (ht.1 i) hz n).1,
    fun i _ hz => (mover_estimate (ht.1 i) hz n).2⟩

omit [FiniteDimensional ℝ E] in
lemma in_work (K : ℝ) : IsClosed (work E K) ∧ Convex ℝ (work E K) :=
  ⟨isClosed_closedBall.prod isClosed_closedBall,(convex_closedBall ..).prod (convex_closedBall ..)⟩

end HaefligerThurston.Placement
