import FiniteDirect.Order
import FiniteDirect.GermBasic
import Mathlib.Topology.IsLocalHomeomorph

/-!
The topology of germs is étale. The overlap of two representative
sheets is open because pointwise agreement is tested on neighborhoods.
Source and target restrict to open embeddings on every sheet.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma open_on_sheets {s : Set (Arrow E)} :
    IsOpen s ↔ ∀ f : Chart E, IsOpen (sheet f ⁻¹' s) := by
  rw [← (isQuotientMap_quotient_mk' (s:=relations E)).isCoinducing.isOpen_preimage,
    isOpen_sigma_iff]
  rfl

lemma sheet_overlap (f g : Chart E) :
    sheet g ⁻¹' Set.range (sheet f) =
      Subtype.val ⁻¹' (f.map.source ∩ interior {x : E | f.map x = g.map x}) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨h,q⟩ := germ_eq.mp e
    have p : x.val ∈ f.map.source ∩ interior {x : E | f.map x = g.map x} :=
      ⟨x.property,mem_interior_iff_mem_nhds.mpr q⟩
    change y.val ∈ f.map.source ∩ interior {x : E | f.map x = g.map x}
    exact h ▸ p
  · rintro ⟨h,q⟩
    exact ⟨⟨y.val,h⟩,germ_eq.mpr ⟨rfl,mem_interior_iff_mem_nhds.mp q⟩⟩

lemma sheet_range_open (f : Chart E) : IsOpen (Set.range (sheet f)) := by
  apply open_on_sheets.mpr
  intro g
  rw [sheet_overlap]
  exact (f.map.open_source.inter isOpen_interior).preimage continuous_subtype_val

lemma sheet_open (f : Chart E) : IsOpenEmbedding (sheet f) :=
  ⟨IsEmbedding.of_comp (sheet_continuous f) continuous_src IsEmbedding.subtypeVal,
    sheet_range_open f⟩

lemma restrict_sheet {Y : Type} [TopologicalSpace Y] {F : Arrow E → Y} (f : Chart E)
    (h : IsOpenEmbedding (F ∘ sheet f)) :
    IsOpenEmbedding ((Set.range (sheet f)).domRestrict F) := by
  let e := (sheet_open f).isEmbedding.toHomeomorph
  have eq : (Set.range (sheet f)).domRestrict F = (F ∘ sheet f) ∘ e.symm := by
    funext a
    obtain ⟨x,rfl⟩ := e.surjective a
    rw [Function.comp_apply,e.symm_apply_apply]
    rfl
  rw [eq]
  exact h.comp e.symm.isOpenEmbedding

lemma src_sheet_open (f : Chart E) :
    IsOpenEmbedding ((Set.range (sheet f)).domRestrict src) :=
  restrict_sheet f f.map.open_source.isOpenEmbedding_subtypeVal

lemma tgt_sheet_open (f : Chart E) :
    IsOpenEmbedding ((Set.range (sheet f)).domRestrict tgt) :=
  restrict_sheet f f.map.isOpenEmbedding_restrict

lemma src_localHomeomorph : IsLocalHomeomorph (src (E:=E)) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro a
  obtain ⟨f,u,hu,rfl⟩ := represent a
  exact ⟨Set.range (sheet f),(sheet_range_open f).mem_nhds ⟨⟨u,hu⟩,rfl⟩,src_sheet_open f⟩

lemma tgt_localHomeomorph : IsLocalHomeomorph (tgt (E:=E)) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro a
  obtain ⟨f,u,hu,rfl⟩ := represent a
  exact ⟨Set.range (sheet f),(sheet_range_open f).mem_nhds ⟨⟨u,hu⟩,rfl⟩,tgt_sheet_open f⟩

lemma sheet_local {X : Type} [TopologicalSpace X] {F : X → Arrow E}
    (h : Continuous F) (a : X) (f : Chart E) (u : E)
    (hu : u ∈ f.map.source) (e : F a = germ f u hu) :
    ∀ᶠ z in 𝓝 a, ∃ hz : src (F z) ∈ f.map.source, F z = germ f (src (F z)) hz := by
  have m : F a ∈ Set.range (sheet f) := ⟨⟨u,hu⟩,e.symm⟩
  filter_upwards [h.continuousAt.preimage_mem_nhds ((sheet_range_open f).mem_nhds m)] with z hz
  obtain ⟨x,hx⟩ := hz
  rw [← hx]
  exact ⟨x.property,rfl⟩

variable {X : Type} [TopologicalSpace X] {F : X → Arrow E} {a : X}

lemma continuousAt_of_sheet (f : Chart E) (h : ContinuousAt (src ∘ F) a)
    (e : ∀ᶠ z in 𝓝 a, ∃ hz : src (F z) ∈ f.map.source, F z = germ f (src (F z)) hz) :
    ContinuousAt F a := by
  obtain ⟨ha,eq⟩ := e.self_of_nhds
  let u : f.map.source := ⟨src (F a),ha⟩
  apply tendsto_def.mpr
  intro s hs
  have hs' : s ∈ 𝓝 (sheet f u) := by rw [show sheet f u = F a from eq.symm]; exact hs
  have hu := (sheet_continuous f).continuousAt.preimage_mem_nhds hs'
  have him := f.map.open_source.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hu
  filter_upwards [h.preimage_mem_nhds him,e] with z hz he
  obtain ⟨v,hv,ev⟩ := hz
  obtain ⟨p,q⟩ := he
  have t : (⟨src (F z),p⟩ : f.map.source) = v := Subtype.ext ev.symm
  have j : F z = sheet f v := q.trans (congrArg (sheet f) t)
  exact (show F z ∈ s from j.symm ▸ (show sheet f v ∈ s from hv))

lemma continuous_iff_local_sheet :
    Continuous F ↔ Continuous (src ∘ F) ∧ ∀ a, ∃ f : Chart E,
      ∀ᶠ z in 𝓝 a, ∃ hz : src (F z) ∈ f.map.source, F z = germ f (src (F z)) hz := by
  constructor
  · intro h
    refine ⟨continuous_src.comp h,fun a => ?_⟩
    obtain ⟨f,u,hu,hf⟩ := represent (F a)
    exact ⟨f,sheet_local h a f u hu hf.symm⟩
  · rintro ⟨h,e⟩
    apply continuous_iff_continuousAt.mpr
    intro a
    obtain ⟨f,hf⟩ := e a
    exact continuousAt_of_sheet f h.continuousAt hf

end FiniteOrderTools.FiniteGerms
