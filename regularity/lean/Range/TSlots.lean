import Range.AContract
import Range.TArrow

/-! # Compact carriers for canonical shapes -/
noncomputable section
namespace HTRange
open FiniteTransport Metric
variable {p n d B : ℕ}

namespace Grid
variable (g : Grid p n d B)

theorem K_dense (S : Set (Addr p)) :
    g.K S ⊆ closure (interior (g.K S)) := by
  apply closure_minimal _ isClosed_closure
  refine Set.iUnion_subset fun a => Set.iUnion_subset fun ha => ?_
  have hm : g.slot a ⊆ g.K S :=
    fun _ hx => subset_closure (Set.mem_iUnion₂.mpr ⟨a,ha,hx⟩)
  have hr : 0 < g.rad a := pow_pos g.pos _
  rw [slot, ← closure_ball _ hr.ne']
  exact closure_mono (interior_maximal (ball_subset_closedBall.trans hm) isOpen_ball)

theorem chart_mem_slot (a : Addr p) {x : E n} (hx : ‖x‖ ≤ 1) : g.chart a x ∈ g.slot a := by
  have hr : 0 < g.rad a := pow_pos g.pos _
  rw [slot, chart, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le hx

theorem exists_chart (a : Addr p) {x : E n} (hx : x ∈ g.slot a) :
    ∃ y : E n, ‖y‖ ≤ 1 ∧ g.chart a y = x := by
  have hr : 0 < g.rad a := pow_pos g.pos _
  refine ⟨(g.rad a)⁻¹ • (x - g.center a), ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_le_one₀ hr,
      ← dist_eq_norm]
    exact mem_closedBall.mp hx
  · rw [chart, smul_inv_smul₀ hr.ne', add_sub_cancel]

theorem chart_mem_K {S : Set (Addr p)} {a : Addr p} (ha : a ∈ S)
    {x : E n} (hx : ‖x‖ ≤ 1) : g.chart a x ∈ g.K S :=
  subset_closure (Set.mem_iUnion₂.mpr ⟨a,ha,g.chart_mem_slot a hx⟩)

theorem K_eqOn {S : Set (Addr p)} {F G : E n → E n}
    (hF : Continuous F) (hG : Continuous G)
    (h : ∀ a ∈ S, ∀ x : E n, ‖x‖ ≤ 1 → F (g.chart a x) = G (g.chart a x)) :
    Set.EqOn F G (g.K S) := by
  apply Set.EqOn.closure _ hF hG
  intro z hz
  obtain ⟨a,ha,hz⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨x,hx,rfl⟩ := g.exists_chart a hz
  exact h a ha x hx

theorem K_mono {S T : Set (Addr p)} (h : S ⊆ T) : g.K S ⊆ g.K T := by
  apply closure_mono
  intro z hz
  obtain ⟨a,ha,hz⟩ := Set.mem_iUnion₂.mp hz
  exact Set.mem_iUnion₂.mpr ⟨a,h ha,hz⟩

end Grid

namespace Shape
variable (s : Shape p B) {g : Grid p n d B}

theorem legal (a : Addr p) (ha : a ∈ s.slots) : Legal B a := ha.1

theorem compact (hg : g.Good) : IsCompact (g.K s.slots) :=
  hg.compact s.slots s.legal

theorem cover (hg : g.Good) : Cover (g.K s.slots) :=
  hg.cover s.slots s.legal

theorem slots_nonempty (hB : 0 < B) : s.slots.Nonempty := by
  refine ⟨(1,0), fun i => Nat.zero_le _, fun v i => ?_⟩
  simp only [join, Pi.zero_apply, Nat.mul_zero, zero_add, pow_add, pow_one]
  exact (s.offset v i).trans (Nat.le_mul_of_pos_right _ (pow_pos hB _))

end Shape
end HTRange
