import Range.AGridDef
import Range.ACenter
import Range.AExtendLayer
import Range.AJoinDef

/-! # Compact selectors and the depth shift -/
noncomputable section
namespace HTRange.A
open FiniteTransport Metric

variable {p n d B L J : ℕ} {g : Grid p n d B} {H : ℝ}

theorem split_of_layer (hB : 4 ≤ B) (lay : ∀ j, Nonempty (Layer g H j))
    (S D : Set (Addr p)) (hS : ∀ a ∈ S, Legal B a) (hD : Admissible B D) :
    Disjoint (g.K (S ∩ D)) (g.K (S \ D)) := by
  classical
  obtain ⟨k,hd⟩ := near_admissible hB hD
  let f : Addr p → ℝ := fun a => if a ∈ D then 1 else 0
  have hf : ∀ a b, Legal B a → Legal B b → Near B k a b → f a = f b := by
    intro a b ha hb h
    simp only [f,hd a b ha hb h]
  obtain ⟨U,hU,hval⟩ := extend_finite lay f hf
  have ht : g.K (S ∩ D) ⊆ {x | U x = 1} := by
    apply closure_minimal _ (isClosed_eq hU.continuous continuous_const)
    intro z hz
    obtain ⟨a,ha,hz⟩ := Set.mem_iUnion₂.mp hz
    exact (hval a (hS a ha.1) z hz).trans (ite_eq_left ha.2)
  have hn : g.K (S \ D) ⊆ {x | U x = 0} := by
    apply closure_minimal _ (isClosed_eq hU.continuous continuous_const)
    intro z hz
    obtain ⟨a,ha,hz⟩ := Set.mem_iUnion₂.mp hz
    exact (hval a (hS a ha.1) z hz).trans (ite_eq_right ha.2)
  exact Set.disjoint_left.mpr fun z h hz =>
    one_ne_zero ((show U z = 1 from ht h).symm.trans (hn hz))

namespace Digits
variable {s : Params p n d B L J} (V : Digits s)

theorem chart_up (a : Addr p) (ha : Legal B a) (x : E n) :
    V.grid.chart (up B a) x = V.F 0 a + s.q • (V.grid.chart a x) := by
  change V.center (up B a) + s.q^(a.1+1+1) • x =
    V.F 0 a + s.q • (V.center a + s.q^(a.1+1) • x)
  rw [V.center_up a ha,smul_add,smul_smul,pow_succ' _ (a.1+1),add_assoc]

theorem maps_up (lay : ∀ j, Nonempty (Layer V.grid s.H j)) :
    Maps V.grid (up B) := by
  have hf (a b : Addr p) (ha : Legal B a) (hb : Legal B b) (h : Near B 0 a b) :
      V.F 0 a = V.F 0 b := by
    obtain ⟨h1,h2⟩ := near_prefix s.hB ha hb h
    exact V.same _ _ _ ha hb (Nat.zero_le _) (Nat.zero_le _) h1.1 h2
  obtain ⟨U,hU,hval⟩ := extend_finite lay _ hf
  have he (a : Addr p) (ha : Legal B a) (x : E n) (hx : ‖x‖ ≤ 1) :
      U (V.grid.chart a x) = V.F 0 a := by
    apply hval a ha
    have hr : 0 ≤ V.grid.rad a := (pow_pos V.grid.pos _).le
    rw [Grid.slot, mem_closedBall, Grid.chart, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr hx
  refine ⟨fun x => U x + s.q • x, fun x => s.q⁻¹ • (x - U x),
    hU.add (contDiff_id.const_smul _), (contDiff_id.sub hU).const_smul _, ?_⟩
  intro a ha hu x hx
  dsimp only
  rw [he a ha x hx, he _ hu x hx, V.depth_zero a ha, V.chart_up a ha,
    add_sub_cancel_left, inv_smul_smul₀ s.pos.ne']
  exact ⟨rfl,rfl⟩

end Digits
end HTRange.A
