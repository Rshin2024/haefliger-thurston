import Audit.Etale
import Audit.Germ

/-! Continuity of the groupoid operations for the quotient topology on germs. -/
noncomputable section
namespace RegularityProfile.Audit
open Filter
open scoped Topology

variable [Regularity] {n : ℕ}

/-- Inversion takes a local sheet to the inverse chart at the target point. -/
theorem continuous_invG : Continuous (invG (n := n)) := by
  apply continuous_on_sheets.mpr
  intro f
  let φ : f.val.source → (invChart f).val.source :=
    fun x => ⟨f.val x, f.val.map_source x.property⟩
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_domRestrict.mp f.val.continuousOn
  exact ((sheet_continuous (invChart f)).comp hφ).congr fun x =>
    (invG_germ f x.val x.property).symm

/-- Inversion is a homeomorphism of the full germ space. -/
def inversionHomeo (n : ℕ) : Arrow n ≃ₜ Arrow n where
  toFun := invG
  invFun := invG
  left_inv := invG_invG
  right_inv := invG_invG
  continuous_toFun := continuous_invG
  continuous_invFun := continuous_invG

private theorem compG_sheet {a b : Arrow n} (h : target a = source b)
    {f g : Chart n} (ha : ∃ i, a = germ f (source a) i)
    (hb : ∃ j, b = germ g (source b) j) :
    ∃ k, compG a b = germ (thenMap f g) (source (compG a b)) k := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have he : f.val (source a) = source b := (congrArg target hi).symm.trans h
  have ht : f.val (source a) ∈ g.val.source := he.symm ▸ j
  have hb' : b = germ g (f.val (source a)) ht :=
    hj.trans (germ_eq.mpr ⟨he.symm, EventuallyEq.rfl⟩)
  have hc : compG a b = germ (thenMap f g) (source a) ⟨i,ht⟩ :=
    compG_eq ⟨f, g, source a, i, ht, hi, hb', rfl⟩
  rw [hc]
  exact ⟨⟨i, ht⟩, rfl⟩

/-- For a continuous family of matching pairs, compose on the intersection
of the two neighborhoods on which actual chart representatives are fixed. -/
theorem continuous_compG {X : Type} [TopologicalSpace X] {a b : X → Arrow n}
    (ha : Continuous a) (hb : Continuous b)
    (h : ∀ x, target (a x) = source (b x)) :
    Continuous (fun x => compG (a x) (b x)) := by
  obtain ⟨hsa, ha'⟩ := continuous_iff_local_sheet.mp ha
  have hb' := (continuous_iff_local_sheet.mp hb).2
  apply continuous_iff_local_sheet.mpr
  constructor
  · exact hsa.congr fun x => (source_compG (h x)).symm
  intro x
  obtain ⟨f, hf⟩ := ha' x
  obtain ⟨g, hg⟩ := hb' x
  refine ⟨thenMap f g, ?_⟩
  exact (hf.and hg).mono fun y hfg => compG_sheet (h y) hfg.1 hfg.2

/-- The composable-pair space has the subspace topology from the product. -/
theorem continuous_compG_on_pairs :
    Continuous (fun p : {z : Arrow n × Arrow n // target z.1 = source z.2} =>
      compG p.val.1 p.val.2) :=
  continuous_compG continuous_subtype_val.fst continuous_subtype_val.snd fun p => p.property

end RegularityProfile.Audit
