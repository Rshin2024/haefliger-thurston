import FullSlotRoomMix

/-!
# An exact chamber cutoff on the support of the whole family
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Stage
open Filter Set Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Graph Graph.Color

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ}
  (X : Stage ι I) (a : Weight I) (u : X.allowed) (c : Key X.tag)

abbrev chamber := (X.cells.block X.coordinates u a c).patch ∅

omit [Nonempty ι] in
lemma chamber_inside {w : Witness a} {i : I} {r : ℝ} {z : Ports X.tag}
    (h : z ∈ (X.chamber a u c).area.zone w r i) : (frame X.tag).symm z ∈ X.room.cell c := by
  have he := X.cells.block_open X.coordinates u (k:=c) (s:=∅) h
  apply window
  intro j hj
  apply (open_iff _ _ _ _).mp
  have v := value X.anchor X.reserved ((frame X.tag).symm z) (⟨j,hj⟩ : X.reserved)
  change (frame X.tag ((frame X.tag).symm z)).2.1 ⟨j,hj⟩ =
    coord X.anchor ((frame X.tag).symm z) j at v
  rw [Equiv.apply_symm_apply] at v
  rw [← v]
  exact he ⟨j,hj⟩

omit [Nonempty ι] in
lemma chamber_choose (w : Witness a) {r : ℝ} (hr : 0 ≤ r) :
    ∃ χ : I → Ports X.tag → ℝ, CostField w χ ∧
      ∀ᶠ i in cofinite, ∀ z ∈ (X.stratum a u).area.zone w r i,
        (χ i z = if (frame X.tag).symm z ∈ X.room.cell c then 1 else 0) := by
  obtain ⟨R,χ,_,hχ,h⟩ := (X.chamber a u c).localize w r hr
  refine ⟨χ,hχ,?_⟩
  filter_upwards [h] with i hi
  intro z hz
  obtain ⟨b,hb⟩ := (Slit.Layers.total_zone (X.cells.block X.coordinates u a) ∅ w r i z).mp hz
  by_cases e : (frame X.tag).symm z ∈ X.room.cell c
  · have eq : b = c := by
      by_contra hn
      exact disjoint_left.mp (X.room.separate b c hn) (X.chamber_inside a u b hb) e
    subst b
    rw [ite_eq_left e]
    exact hi.1 _ hb
  rw [ite_eq_right e]
  exact hi.2.1 _ (fun hz => e (X.chamber_inside a u c hz))

omit [Nonempty ι] in
omit [DecidableEq ι] in
lemma chamber_extend {w : Witness a} {χ : I → Ports X.tag → ℝ}
    (hc : CostField w χ) {f g : I → Point n → Ports X.tag → Ports X.tag}
    (hf : Extension w f) (hg : Extension w g) :
    Extension w (fun i t z => χ i z • f i t z + (g i t z + (-χ i z) • g i t z)) := by
  obtain ⟨b,hb,eb⟩ := hf
  obtain ⟨d,hd,ed⟩ := hg
  let pr := ContinuousLinearMap.snd ℝ (Param n) (Ports X.tag)
  have h := hc.pre pr
  refine ⟨_,(hb.smul h).add (hd.add (hd.smul h.neg)),?_⟩
  filter_upwards [eb,ed] with i hi hk
  intro t z
  simp only [Pi.add_apply,Pi.neg_apply,hi,hk]
  rfl

end HaefligerThurston.Fourier.Vertical.Stage
