import WeightedCEBandComplex

/-!
# The quotient presenting the truncated Lie algebra

The kernel of the mask on the positive algebra is precisely the
subspace of fields in upper degrees. The induced bijection with
the image model respects the bracket of representatives.
-/

namespace HaefligerThurston.WeightedCE.Grading
noncomputable section

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {G : Grading L}
  {a N : ℤ} {x : L} {ha : 0 ≤ a}

theorem above_cut (N : ℤ) (hx : x ∈ G.lower a) : x - G.mask N x ∈ G.lower N := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,_,ht⟩ := hx
    have e : G.mask N x = if t < N then x else 0 := mask_pure N (⟨t,x,ht⟩ : Slot G)
    rw [e]
    split
    · rw [sub_self]; exact Submodule.zero_mem _
    · rw [sub_zero]; exact pure_lower (by omega : N ≤ t) ht
  | zero => rw [map_zero,sub_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add,add_sub_add_comm]; exact Submodule.add_mem _ h1 h2
  | smul _ _ _ ih => rw [map_smul,← smul_sub]; exact Submodule.smul_mem _ _ ih

lemma mask_eq_zero (hx : x ∈ G.lower a) : G.mask N x = 0 ↔ x ∈ G.lower N := by
  refine ⟨fun h => ?_,fun h => lower_killed h le_rfl⟩
  simpa only [h,sub_zero] using above_cut N hx

namespace Slice

def fromPositive (G : Grading L) (ha : 0 ≤ a) (N : ℤ) :
    (G.lower a) →ₗ[ℚ] G.Slice a N ha :=
  ((G.mask N).comp (G.lower a).subtype).codRestrict (G.carrier a N)
    (fun x => Submodule.mem_map.mpr ⟨x,x.property,rfl⟩)

lemma fromPositive_surj : Function.Surjective (fromPositive G ha N) := by
  intro x
  obtain ⟨v,hv,e⟩ := incl_mem x
  exact ⟨⟨v,hv⟩,incl_injective e⟩

theorem fromPositive_ker (G : Grading L) (ha : 0 ≤ a) (N : ℤ) :
    (fromPositive G ha N).ker = (G.lower N).comap (G.lower a).subtype := by
  ext x
  rw [LinearMap.mem_ker,Submodule.mem_comap,← map_eq_zero_iff _ incl_injective]
  exact mask_eq_zero x.property

def quotient (G : Grading L) (ha : 0 ≤ a) (N : ℤ) :
    ((G.lower a) ⧸ (G.lower N).comap (G.lower a).subtype) ≃ₗ[ℚ] G.Slice a N ha :=
  (Submodule.quotEquivOfEq _ _ (fromPositive_ker G ha N).symm).trans
    ((fromPositive G ha N).quotKerEquivOfSurjective fromPositive_surj)

lemma bracket_repr (x y : G.lower a) :
    ⁅fromPositive G ha N x,fromPositive G ha N y⁆ =
      fromPositive G ha N ⟨⁅x.val,y.val⁆,lower_closes ha _ x.property _ y.property⟩ := by
  apply incl_injective
  exact mask_bracket_lower N ha x.property y.property

end Slice
end
end HaefligerThurston.WeightedCE.Grading
