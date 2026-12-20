import Orbit.AEnergy

/-! Riesz representation of scalar observations with a common bound over
finite sets of pairwise distinct tie classes. -/
noncomputable section
namespace HTOrbit
open MeasureTheory Filter
open scoped Topology

variable {d : Shape} {G Y : Type}
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasure μ] {tie : Y → G → G → Prop}
  {u : Ultrafilter ℕ} {U : G → C(Y,ℝ) → Weight d} {D : Weight d}

variable [Countable G] [T2Space Y] [SecondCountableTopology Y]

/-- The same representative functions realize every continuous observation
at their label, agree across tied labels, and have integrable row energy. -/
theorem A_riesz (h : ATest μ tie u U) (hD : signal D) :
    Nonempty (ARiesz μ tie u U D) := by
  obtain ⟨V,hm,hv,hp⟩ := A_row h hD
  have ht := A_row_identify h hD V hv hp
  refine ⟨V,hm,hv,?_,ht,A_energy h hD V hv hp ht⟩
  intro a W
  rw [hp,AE_symm]
  exact AE_lim u hD (h.stable a W)

#print axioms A_riesz
#print axioms A_unique

end HTOrbit
