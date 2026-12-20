import Peak.PForm
import Peak.FTotal
import Peak.LFormLip

/-! A mask is continuous at every band used by a valid draw. -/
namespace Peak.P

theorem form_cont {d : Shape} {n J : ℕ} {G : Grid d n} {W : Weight d}
    {x : E d} {r β a L C : ℝ} (hL : 1 ≤ L) (hC : 1 ≤ C)
    (hG : GridData x r β a L G) (hW : Form G C J W) :
    ∀ k, k < n → Continuous (W k) := by
  obtain ⟨K,hK,h⟩ := form_lip d C L hC hL
  have hp := zero_lt_one.trans_le hK
  have hw : 0 < wh n := by unfold wh; positivity
  intro k hk
  have hLip : LipschitzWith ⟨K * wh n ^ 11, by positivity⟩ (W k) := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [Real.dist_eq]
    exact h hG.total_lip hW k hk y z
  exact hLip.continuous

end Peak.P
