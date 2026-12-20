import Family.GManyIterate
import Family.GManyCycles
import Family.GDirect
import FiniteDirect.RecoveryFinal
import FiniteDirect.RecoveryScale

/-! # Simultaneous independence after passing from a free cube to germs at its center -/
noncomputable section
namespace HTFamily.G
open HTNegative.Reverse
open FiniteOrderTools Strip FiniteTransport.Box FiniteDirect.Recovery

theorem many_center [FiniteDirect.Regularity] {n m : ℕ}
    (h : ManyCycles (obj (unitRegion n)) m) : ManyCycles (obj (center n)) m := by
  obtain ⟨z,hz,hn⟩ := h
  let f := (Scale.atCenter n).map
  refine ⟨fun b => f.push _ (z b), ?_, ?_⟩
  · intro b
    rw [f.d_push, hz, map_zero]
  intro l t ht a i hi w hw
  let y := ∑ j, a j • z (t j)
  have closed : (obj (unitRegion n)).d m y = 0 := by
    simp only [y, map_sum, map_zsmul, hz, smul_zero, Finset.sum_const_zero]
  have fill : (obj (center n)).d (m+1) w = f.push (m+1) y := by
    simpa only [y, map_sum, map_zsmul] using hw
  obtain ⟨v,hv⟩ := Scale.lift_boundary y closed w fill
  exact hn l t ht a i hi v hv


theorem origin_cycles {d : ℕ} [NeZero d] (h : Many.IndependentFamily d) :
    ManyCycles (@FiniteTransport.Box.obj (reg d) (2*d) (center (2*d))) (2*d+1) := by
  let _ := reg d
  exact many_center (many_free d (joint_many_cycles h))

theorem filling_range {d : ℕ} [NeZero d] (x : Space d) :
    ∀ k ≤ 2*d+1, @FiniteDirect.Recovery.Fill (reg d) (2*d) k := by
  let _ := reg d
  have hn : 0 < 2*d := by have := NeZero.pos d; omega
  intro k hk
  exact boundary_fill (relative _ _) (null_of_plain_pi hn x (through_succ d x k hk))

end HTFamily.G
