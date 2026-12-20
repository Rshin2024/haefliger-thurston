import Audit.EtaleCore
import Mathlib.Topology.IsLocalHomeomorph

/-! Étale charts for the precise quotient used in Uniform.Question. -/
noncomputable section
namespace RegularityProfile.Audit
open Filter Topology
open scoped Topology

variable [Regularity] {n : ℕ}

theorem open_on_sheets {A : Set (Arrow n)} :
    IsOpen A ↔ ∀ f : Chart n, IsOpen (sheet f ⁻¹' A) := by
  rw [← (isQuotientMap_quot_mk (r := @same _ n)).isCoinducing.isOpen_preimage,
    isOpen_sigma_iff]
  rfl

/-- On another chart the overlap with any part of a sheet is computed
by taking the interior of the equality set of the two representatives. -/
theorem sheet_overlap (f g : Chart n) (U : Set f.val.source) :
    sheet g ⁻¹' (sheet f '' U) =
      Subtype.val ⁻¹' ((Subtype.val '' U) ∩ interior {x : E n | f.val x = g.val x}) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨e, he⟩ := germ_eq.mp hxy
    exact ⟨⟨x, hx, e⟩, mem_interior_iff_mem_nhds.mpr (e ▸ he)⟩
  · rintro ⟨⟨x, hx, he⟩, h⟩
    refine ⟨x, hx, germ_eq.mpr ⟨he, ?_⟩⟩
    exact he.symm ▸ mem_interior_iff_mem_nhds.mp h

theorem sheet_openMap (f : Chart n) : IsOpenMap (sheet f) := by
  intro U hU
  apply open_on_sheets.mpr
  intro g
  rw [sheet_overlap]
  exact ((f.val.open_source.isOpenMap_subtype_val U hU).inter isOpen_interior).preimage
    continuous_subtype_val

theorem sheet_open (f : Chart n) : IsOpenEmbedding (sheet f) :=
  .of_continuous_injective_isOpenMap (sheet_continuous f)
    (fun _ _ h => Subtype.ext (germ_eq.mp h).1) (sheet_openMap f)

/-- The sheets cover, and a map is locally a homeomorphism if its
composition with each of those sheets is an open embedding. -/
theorem localHomeomorph_of_sheets {Y : Type} [TopologicalSpace Y] {F : Arrow n → Y}
    (h : ∀ f : Chart n, IsOpenEmbedding (F ∘ sheet f)) : IsLocalHomeomorph F := by
  intro a
  obtain ⟨f, x, hx, rfl⟩ := represent a
  have he : IsLocalHomeomorphOn F (sheet f '' Set.univ) :=
    (h f).isLocalHomeomorph.isLocalHomeomorphOn.of_comp_right
      (sheet_open f).isLocalHomeomorph.isLocalHomeomorphOn
  exact he _ ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩

theorem source_localHomeomorph : IsLocalHomeomorph (source (n := n)) :=
  localHomeomorph_of_sheets fun f => f.val.open_source.isOpenEmbedding_subtypeVal

theorem target_localHomeomorph : IsLocalHomeomorph (target (n := n)) :=
  localHomeomorph_of_sheets fun f => f.val.isOpenEmbedding_restrict

/-- On a neighborhood of any parameter value, one chart represents
the entire family at the continuously varying source points. -/
theorem continuous_iff_local_sheet {Y : Type} [TopologicalSpace Y] {F : Y → Arrow n} :
    Continuous F ↔ Continuous (source ∘ F) ∧ ∀ y, ∃ f : Chart n,
      ∀ᶠ z in 𝓝 y, ∃ h : source (F z) ∈ f.val.source, F z = germ f (source (F z)) h := by
  constructor
  · intro hc
    refine ⟨continuous_source.comp hc, fun y => ?_⟩
    obtain ⟨f, x, hx, he⟩ := represent (F y)
    have hy : F y ∈ Set.range (sheet f) := ⟨⟨x, hx⟩, he⟩
    refine ⟨f, ?_⟩
    filter_upwards [((sheet_open f).isOpen_range.preimage hc).mem_nhds hy] with z hz
    obtain ⟨u, hu⟩ := hz
    rw [← hu]
    exact ⟨u.property, rfl⟩
  · rintro ⟨hc, hl⟩
    constructor
    intro A hA
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨f, hf⟩ := hl y
    let V := Subtype.val '' (sheet f ⁻¹' A)
    have hv : IsOpen V :=
      f.val.open_source.isOpenMap_subtype_val _ (hA.preimage (sheet_continuous f))
    obtain ⟨h, he⟩ := hf.self_of_nhds
    have hV : source (F y) ∈ V := ⟨⟨_, h⟩, show germ f _ h ∈ A from he ▸ hy, rfl⟩
    filter_upwards [(hv.preimage hc).mem_nhds hV, hf] with z hz hloc
    obtain ⟨u, hu, hu'⟩ := hz
    obtain ⟨p, hp⟩ := hloc
    have eq : F z = sheet f u := hp.trans (germ_eq.mpr ⟨hu'.symm, EventuallyEq.rfl⟩)
    exact show F z ∈ A from eq.symm ▸ (show sheet f u ∈ A from hu)

end RegularityProfile.Audit
