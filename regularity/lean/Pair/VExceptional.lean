import Pair.QAction

/-! # Small exceptional sets near the zero covector -/
namespace HTPair.Dynamics
open MeasureTheory Metric Set
open scoped ENNReal

variable {d : Shape} {G : Type} [Group G]

theorem small_covectors (P : Dynamics d G) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ P.measure {x : P.X | ‖x.2‖ < δ} ≤ ENNReal.ofReal ε := by
  let S (n : ℕ) : Set P.X := univ ×ˢ ball (0 : E d) (1 / ((n : ℝ) + 1))
  have hS (n : ℕ) : MeasurableSet (S n) := MeasurableSet.univ.prod measurableSet_ball
  have hm : Antitone S := by
    intro m n h x hx
    exact ⟨hx.1, ball_subset_ball (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr h) (1 : ℝ))) hx.2⟩
  have hfin : P.measure (S 0) ≠ ∞ := by
    unfold S measure
    rw [Measure.prod_prod, scaled, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (measure_ne_top _ _)
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (mass_pos d).ne') measure_ball_lt_top.ne)
  have hzero : P.measure (⋂ n, S n) = 0 := by
    have hsub : (⋂ n, S n) ⊆ univ ×ˢ ({0} : Set (E d)) := by
      intro x hx
      refine ⟨mem_univ _, ?_⟩
      change x.2 = 0
      by_contra hn
      obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hn)
      have hlt := mem_ball.mp (Set.mem_iInter.mp hx n).2
      rw [dist_zero_right] at hlt
      exact hn'.not_ge hlt.le
    apply measure_mono_null hsub
    rw [measure, Measure.prod_prod, scaled, Measure.smul_apply, smul_eq_mul,
      measure_singleton, mul_zero, mul_zero]
  rw [hm.measure_iInter (fun n => (hS n).nullMeasurableSet) ⟨0, hfin⟩] at hzero
  obtain ⟨n, hn⟩ := iInf_lt_iff.mp (hzero.trans_lt (ENNReal.ofReal_pos.mpr he))
  refine ⟨1 / ((n : ℝ) + 1), by positivity, le_trans (measure_mono ?_) hn.le⟩
  intro x hx
  exact ⟨mem_univ _, mem_ball.mpr (by rwa [dist_zero_right])⟩

end HTPair.Dynamics
