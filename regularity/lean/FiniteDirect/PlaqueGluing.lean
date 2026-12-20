import FiniteDirect.Order
import FiniteDirect.PlaqueBasic

/-!
# Gluing compatible germs along a compact set

The neighborhood of agreement for a pair of representatives can depend
on both centers. A finite cover by smaller balls lets us check all
possible choices of a representative near each point at once.
-/
noncomputable section
namespace FiniteTransport.Plaque
open Filter
open scoped Topology

/-- A locally coherent family of germs on a compact subset has a
single representative on the ambient space. The target needs no
topology and the compact subset may be empty. -/
lemma glue_on {Z Y : Type} [MetricSpace Z] [Nonempty Y] {K : Set Z}
    (hc : IsCompact K) (f : ↥K → Z → Y)
    (h : ∀ a : ↥K, ∀ᶠ b in 𝓝 a, f a =ᶠ[𝓝 b.val] f b) :
    ∃ F : Z → Y, ∀ a : ↥K, F =ᶠ[𝓝 a.val] f a := by
  classical
  choose r hr he using fun a => Metric.eventually_nhds_iff.mp (h a)
  let U : ↥K → Set Z := fun a => Metric.ball a.val (r a / 2)
  let B : ↥K → Set Z := fun a => Metric.closedBall a.val (r a / 2)
  have cover : K ⊆ ⋃ a, U a := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hr _))⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U (fun _ => Metric.isOpen_ball) cover
  -- Any closed ball of this finite family containing z may supply F z.
  let active (z : Z) := ∃ b ∈ s, z ∈ B b
  let F (z : Z) := if hz : active z then f hz.choose z else Classical.arbitrary Y
  refine ⟨F, ?_⟩
  intro a
  -- A ball missing a stays away. A ball meeting a prescribes its germ.
  have same : ∀ᶠ z in 𝓝 a.val, ∀ b ∈ s, z ∈ B b → f b z = f a z := by
    apply (eventually_all_finset s).mpr
    intro b _
    by_cases hb : a.val ∈ B b
    · have hab : dist a b < r b :=
        lt_of_le_of_lt (Metric.mem_closedBall.mp hb) (half_lt_self (hr b))
      filter_upwards [he b hab] with z hz
      exact fun _ => hz
    · have hB : IsClosed (B b) := Metric.isClosed_closedBall
      filter_upwards [hB.compl_mem_nhds hb] with z hz
      exact fun hzb => (hz hzb).elim
  obtain ⟨b, hb, ha⟩ := Set.mem_iUnion₂.mp (hs a.property)
  have hu : IsOpen (U b) := Metric.isOpen_ball
  filter_upwards [hu.mem_nhds ha, same] with z hz hsame
  have ha' : active z := ⟨b, hb, Metric.ball_subset_closedBall hz⟩
  rw [show F z = f ha'.choose z from dite_eq_left ha']
  exact hsame _ ha'.choose_spec.1 ha'.choose_spec.2

end FiniteTransport.Plaque
