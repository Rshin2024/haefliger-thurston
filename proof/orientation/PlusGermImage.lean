import PlusGermClosed

/-!
# Image of the oriented framed space inside the full path fiber
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus
open scoped Topology unitInterval
open Set
variable {n : ℕ}

lemma range_forget (n : ℕ) : range (forget n) =
    {z : Framed n | z.val.1 ∈ range (forgetGerm n)} ∩
      ⋂ t : I, {z : Framed n | path z t ∈ range (forgetLinear n)} := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨x.val.1,rfl⟩,mem_iInter.mpr (fun t => ⟨x.val.2 t,rfl⟩)⟩
  rintro ⟨⟨w,hw⟩,h⟩
  choose f he using (show ∀ t : I, ∃ a, forgetLinear n a = z.val.2 t from
    fun t => mem_iInter.mp h t)
  have c : Continuous f := by
    apply (linear_embedding n).isEmbedding.continuous_iff.mpr
    exact z.val.2.continuous.congr fun t => (he t).symm
  have h₀ : f 0 = classifier n w := by
    apply (linear_embedding n).injective
    rw [he,z.property.1,square,hw]
  have h₁ : f 1 = pole n := (linear_embedding n).injective ((he 1).trans z.property.2)
  exact ⟨⟨(w,⟨f,c⟩),h₀,h₁⟩,Subtype.ext (Prod.ext hw (ContinuousMap.ext he))⟩

theorem closed_embedding (n : ℕ) : Topology.IsClosedEmbedding (forget n) := by
  refine ⟨embedding n,?_⟩
  rw [range_forget]
  exact IsClosed.inter ((germ_embedding n).isClosed_range.preimage
    (show Continuous (fun z : Framed n => z.val.1) by fun_prop))
    (isClosed_iInter fun t => (linear_embedding n).isClosed_range.preimage
      (show Continuous fun z : Framed n => path z t from
        continuous_subtype_val.snd.eval continuous_const))

end HaefligerThurston.Geometric.Plus
