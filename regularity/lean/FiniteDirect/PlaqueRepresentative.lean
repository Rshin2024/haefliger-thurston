import FiniteDirect.Order
import FiniteDirect.PlaqueField
import FiniteDirect.PlaqueGluing

/-!
# A supported representative of a field of plaque germs

Glue over the diagonal above a closed spatial ball. The gluing may
give arbitrary values elsewhere. Enlarging the initial support radius
before gluing allows us to replace those values by the identity.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Plaque
open Filter
open scoped Topology

variable {k n : ℕ}

/-- A single family representing the prescribed germs above a ball. -/
private lemma on_ball (d : Field n k) (R : ℝ) :
    ∃ T : Data n k, ∀ a x, ‖x‖ ≤ R → Here T (d.maps a x) a x := by
  let D : Δ k × E n → Δ k × Δ k × E n := fun p => (p.1, p.1, p.2)
  let K := D '' (Set.univ ×ˢ Metric.closedBall 0 R)
  have hD : Continuous D := by fun_prop
  have hc : IsCompact K := (isCompact_univ.prod (isCompact_closedBall 0 R)).image hD
  let q : ↥K → Δ k × E n := fun p => (p.val.1, p.val.2.2)
  have hq : Continuous q := by fun_prop
  have diag (a : ↥K) : D (q a) = a.val := by
    obtain ⟨_, _, e⟩ := a.property
    change D (a.val.1, a.val.2.2) = a.val
    rw [← e]
  let f : ↥K → Δ k × Δ k × E n → E n :=
    fun a p => d.maps (q a).1 (q a).2 p.1 p.2.1 p.2.2
  have compatible (a : ↥K) : ∀ᶠ b in 𝓝 a, f a =ᶠ[𝓝 b.val] f b := by
    filter_upwards [(hq.tendsto a).eventually (d.agreement (q a).1 (q a).2)] with b hb
    rw [← diag b]
    exact hb
  obtain ⟨F, hF⟩ := glue_on hc f compatible
  refine ⟨fun a b x => F (a, b, x), ?_⟩
  intro a x hx
  have ha : (a, a, x) ∈ K :=
    ⟨(a, x), ⟨Set.mem_univ _, mem_closedBall_zero_iff.mpr hx⟩, rfl⟩
  exact hF ⟨(a, a, x), ha⟩

/-- The new radius is strictly larger than the one in the exterior
condition. At the new boundary both formulas give the same germ. -/
lemma representative (d : Field n k) : ∃ T : Data n k, Supported T ∧ Represents d T := by
  obtain ⟨R, ext⟩ := d.exterior
  obtain ⟨F, hF⟩ := on_ball d (R + 1)
  let T : Data n k := fun a b x => if ‖x‖ ≤ R + 1 then F a b x else x
  refine ⟨T, ⟨R + 1, fun _ _ _ hx => ite_eq_right hx.not_ge⟩, ?_⟩
  intro a x
  have cn : Continuous (fun p : Δ k × Δ k × E n => ‖p.2.2‖) := by fun_prop
  have inner : ∀ᶠ p : Δ k × Δ k × E n in 𝓝 (a, a, x),
      ‖p.2.2‖ ≤ R + 1 → F p.1 p.2.1 p.2.2 = d.maps a x p.1 p.2.1 p.2.2 := by
    rcases le_or_gt ‖x‖ (R + 1) with hx | hx
    · exact (hF a x hx).mono fun _ e _ => e
    · filter_upwards [(isOpen_lt continuous_const cn).mem_nhds
        (show (a, a, x) ∈ {p : Δ k × Δ k × E n | R + 1 < ‖p.2.2‖} from hx)] with p hp
      exact fun h => (not_lt_of_ge h hp).elim
  have outer : ∀ᶠ p : Δ k × Δ k × E n in 𝓝 (a, a, x),
      ¬ ‖p.2.2‖ ≤ R + 1 → p.2.2 = d.maps a x p.1 p.2.1 p.2.2 := by
    rcases lt_or_ge R ‖x‖ with hx | hx
    · exact (ext a x hx).mono fun _ e _ => e.symm
    · have hlo : ‖x‖ < R + 1 := hx.trans_lt (lt_add_one R)
      filter_upwards [(isOpen_lt cn continuous_const).mem_nhds
        (show (a, a, x) ∈ {p : Δ k × Δ k × E n | ‖p.2.2‖ < R + 1} from hlo)] with p hp
      exact fun h => (h (le_of_lt hp)).elim
  filter_upwards [inner, outer] with p hi ho
  dsimp only [T]
  split
  · exact hi ‹_›
  · exact ho ‹_›

end FiniteTransport.Plaque
