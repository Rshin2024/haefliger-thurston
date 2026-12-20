import Range.LInverseOn
import Range.LCut

/-!
# Cutting off the inverse on the target

A smooth target cutoff produces a global Cʳ map. Restriction of the
source to the inverse image of the cutoff's plateau then gives an
exact left inverse on an open neighborhood of the compact carrier.
-/
noncomputable section
namespace HTRange

open FiniteTransport Filter Set
open scoped ContDiff Topology

variable {n r : ℕ} {K U : Set (E n)}

/-- A global Cʳ extension of the inverse near the image of a compact set. -/
theorem left_of_injective_on (f : E n → E n) (hf : ContDiff ℝ r f) (hr : 1 ≤ r)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hi : Set.InjOn f U)
    (hu : ∀ x ∈ U, IsUnit (fderiv ℝ f x)) :
    ∃ (G : E n → E n) (W : Set (E n)), ContDiff ℝ r G ∧ IsOpen W ∧ K ⊆ W ∧
      (∀ x ∈ W, G (f x) = x) ∧ IsOpen (f '' W) := by
  obtain ⟨ho,φ,hφ,he⟩ := inverse_on f hf hr hU hi hu
  obtain ⟨D,χ,hD,hs,hχ,hnear,hoff⟩ := Local.cutoff (hK.image hf.continuous)
    ho (image_mono hKU)
  let W := U ∩ f ⁻¹' interior {y | χ y = 1}
  have hw : IsOpen W := hU.inter (isOpen_interior.preimage hf.continuous)
  have hwu : W ⊆ U := inter_subset_left
  refine ⟨fun y => χ y • φ y, W, Local.smooth_cut hφ ho hD hs hχ hoff, hw, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨hKU hx, mem_interior_iff_mem_nhds.mpr (hnear (f x) ⟨x,hx,rfl⟩)⟩
  · intro x hx
    have hn : χ (f x) = 1 :=
      show f x ∈ {y | χ y = 1} from interior_subset (show f x ∈ interior {y | χ y = 1} from hx.2)
    change χ (f x) • φ (f x) = x
    rw [hn,one_smul,he x hx.1]
  · exact (inverse_on f hf hr hw (hi.mono hwu) (fun x hx => hu x (hwu hx))).1

end HTRange
