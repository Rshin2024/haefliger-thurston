import FiniteDirect.Order
import FiniteDirect.GermSheets
import FiniteDirect.GermCompose

/-! Continuous composition on the fiber product of germ spaces. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

lemma product_sheet {a b : Arrow E} {f g : Chart E} (e : tgt a = src b)
    (h : ∃ h : src a ∈ f.map.source, a = germ f (src a) h)
    (j : ∃ j : src b ∈ g.map.source, b = germ g (src b) j) :
    ∃ w : src (comp a b e) ∈ (f.thenMap g).map.source,
      comp a b e = germ (f.thenMap g) (src (comp a b e)) w := by
  obtain ⟨h,ha⟩ := h
  obtain ⟨j,hb⟩ := j
  have eq : f.map (src a) = src b := (congrArg tgt ha.symm).trans e
  have hw : f.map (src a) ∈ g.map.source := eq.symm ▸ j
  have he : b = germ g (f.map (src a)) hw :=
    hb.trans (germ_eq.mpr ⟨eq.symm,EventuallyEq.rfl⟩)
  have w : comp a b e = germ (f.thenMap g) (src a) ⟨h,hw⟩ :=
    unique_product (comp_prop a b e) ⟨f,g,_,h,hw,ha,he,rfl⟩
  rw [src_comp]
  exact ⟨_,w⟩

lemma continuous_comp {X : Type} [TopologicalSpace X] {a b : X → Arrow E}
    (ha : Continuous a) (hb : Continuous b) (e : ∀ x, tgt (a x) = src (b x)) :
    Continuous (fun x => comp (a x) (b x) (e x)) := by
  apply continuous_iff_local_sheet.mpr
  constructor
  · simpa only [Function.comp_def,src_comp] using continuous_src.comp ha
  intro x
  obtain ⟨f,hf⟩ := (continuous_iff_local_sheet.mp ha).2 x
  obtain ⟨g,hg⟩ := (continuous_iff_local_sheet.mp hb).2 x
  refine ⟨f.thenMap g,?_⟩
  filter_upwards [hf,hg] with z h j
  exact product_sheet (e z) h j

end FiniteOrderTools.FiniteGerms
