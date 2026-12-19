import TameChart
import CollarTame

/-! The collar's analytic chart hypothesis follows for all actual
compactly supported diffeomorphisms. No extra derivative of the
small factor is required. -/
noncomputable section
namespace HaefligerThurston.Tame
open HaefligerThurston.Rapid

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {g h : Diff E} {n : ℕ}

theorem large_conjugate (g : Diff E) (lo : gauge h 1 ≤ 1) (hi : 1 ≤ gauge h (n+1)) :
    gauge (g*h*g⁻¹) (n+1) ≤ highCost n * chart g (n+1)^((n+1)+2) * gauge h (n+1) := by
  obtain ⟨t,ht,hu,eq,small⟩ := common E n zero_lt_one hi
  have q := small h lo le_rfl
  rw [mul_one] at q
  let a := chart g (n+1)
  have ha : 1 ≤ a := chart_ge g _
  have p : Bound t n g a := by
    apply Bound.of_size ht hu
    apply (gauge_size g (n+1)).mono le_rfl
    apply (gauge_mono _ (Nat.le_succ _)).trans
    unfold a chart
    linarith [gauge_nn g⁻¹ (n+1+1)]
  have r : Bound t n g⁻¹ a := by
    apply Bound.of_size ht hu
    apply (gauge_size g⁻¹ (n+1)).mono le_rfl
    apply (gauge_mono _ (Nat.le_succ _)).trans
    unfold a chart
    linarith [gauge_nn g (n+1+1)]
  have s := ((p.mul ht q).mul ht r).mono le_rfl (high_chart _ ha)
  apply gauge_le
  apply s.unscale ht hu
  rw [mul_assoc _ (gauge _ _) _]
  have k := highCost_nn n
  have z := chart_ge g (n+1)
  exact le_mul_of_one_le_right (by positivity) eq

theorem conjugation (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :
    Collar.Tame E := by
  intro n
  let k := max (lowCost n) (highCost (n-1))
  refine ⟨k,(lowCost_nn _).trans (le_max_left _ _),fun g h e => ?_⟩
  change gauge _ _ ≤ k * chart g n ^ (n+2) * gauge h n
  have hu := gauge_nn h n
  have pn := zero_le_one.trans (chart_ge g n)
  by_cases q : gauge h n ≤ 1
  · exact (small_conjugate g q).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (pow_nonneg pn _)) hu)
  cases n with
  | zero => exact False.elim (q ((gauge_mono _ (Nat.zero_le _)).trans e))
  | succ n =>
    apply (large_conjugate g e (le_of_not_ge q)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (pow_nonneg pn _)) hu

end HaefligerThurston.Tame
