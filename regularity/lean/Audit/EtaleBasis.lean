import Audit.Etale

/-! Identification of continuous source sections on open sets with
maps locally represented by the given regularity's chart diffeomorphisms. -/
noncomputable section
namespace RegularityProfile.Audit
open Filter TopologicalSpace
open scoped Topology

variable [Regularity] {n : ℕ}

theorem sheet_basis (n : ℕ) : IsTopologicalBasis
    {V : Set (Arrow n) | ∃ (f : Chart n) (U : Set f.val.source), IsOpen U ∧ sheet f '' U = V} := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨f, U, hU, rfl⟩
    exact sheet_openMap f U hU
  intro a V ha hV
  obtain ⟨f, x, hx, rfl⟩ := represent a
  refine ⟨_, ⟨f, sheet f ⁻¹' V, hV.preimage (sheet_continuous f), rfl⟩,
    ⟨⟨x,hx⟩, ha, rfl⟩, Set.image_preimage_subset ..⟩

variable {U : Set (E n)}

/-- Global injectivity of the map on U is not required. -/
def LocallyCharted (u : U → E n) : Prop :=
  ∀ x : U, ∃ f : Chart n, ∀ᶠ z in 𝓝 x, z.val ∈ f.val.source ∧ f.val z.val = u z

private theorem same_at_open {f g : Chart n} (hU : IsOpen U) {x : U}
    {h : x.val ∈ f.val.source} {j : x.val ∈ g.val.source}
    (eq : ∀ᶠ z in 𝓝 x, f.val z.val = g.val z.val) :
    germ f x.val h = germ g x.val j := by
  refine germ_eq.mpr ⟨rfl, ?_⟩
  rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq x]
  exact eventually_map.mpr eq

/-- The target values determine a unique continuous source section
precisely for maps given locally by charts. -/
theorem local_chart_iff_section (hU : IsOpen U) (u : U → E n) :
    LocallyCharted u ↔ ∃! s : U → Arrow n,
      Continuous s ∧ (∀ x, source (s x) = x.val) ∧ (∀ x, target (s x) = u x) := by
  have read {s : U → Arrow n} (hs : Continuous s) (hp : ∀ x, source (s x) = x.val)
      (x : U) : ∃ f : Chart n, ∀ᶠ z in 𝓝 x, ∃ h, s z = germ f z.val h := by
    obtain ⟨f, hf⟩ := (continuous_iff_local_sheet.mp hs).2 x
    refine ⟨f, hf.mono fun z hz => ?_⟩
    rw [hp z] at hz
    exact hz
  constructor
  · intro hu
    choose f hf using hu
    let s : U → Arrow n := fun x => germ (f x) x.val (hf x).self_of_nhds.1
    refine ⟨s, ⟨?_, fun _ => rfl, fun x => (hf x).self_of_nhds.2⟩, ?_⟩
    · refine continuous_iff_local_sheet.mpr ⟨continuous_subtype_val, fun x => ⟨f x, ?_⟩⟩
      filter_upwards [(hf x).eventually_nhds] with z hz
      refine ⟨hz.self_of_nhds.1, same_at_open hU (x := z) ?_⟩
      exact ((hf z).and hz).mono fun _ h => h.1.2.trans h.2.2.symm
    · rintro t ⟨hc, hp, ht⟩
      funext x
      obtain ⟨g, hg⟩ := read hc hp x
      obtain ⟨h, he⟩ := hg.self_of_nhds
      refine he.trans (same_at_open hU (x := x) ?_)
      filter_upwards [hg, hf x] with z hz hu'
      obtain ⟨_, ez⟩ := hz
      exact (congrArg target ez.symm).trans ((ht z).trans hu'.2.symm)
  · rintro ⟨s, ⟨hc, hp, ht⟩, _⟩ x
    obtain ⟨f, hf⟩ := read hc hp x
    refine ⟨f, hf.mono fun z hz => ?_⟩
    obtain ⟨h, he⟩ := hz
    exact ⟨h, (congrArg target he.symm).trans (ht z)⟩

end RegularityProfile.Audit
