import Range.SMaskTopo

/-! An admissible address test separates both slots and their accumulation sets. -/
noncomputable section
namespace HTRange.S

variable {p n d B : ℕ} {g : Grid p n d B}

theorem mask_split (hg : g.Good) {U M : Set (Addr p)} (hU : ∀ a ∈ U, Legal B a)
    (hM : Admissible B M) : Split (g.K U) (g.K (U ∩ M)) := by
  have hd := hg.split U M hU hM
  have cover : g.K U ⊆ g.K (U ∩ M) ∪ g.K (U \ M) := by
    apply closure_minimal _ (isClosed_closure.union isClosed_closure)
    intro x hx
    obtain ⟨a,ha,hx⟩ := Set.mem_iUnion₂.mp hx
    by_cases h : a ∈ M
    · exact Or.inl (slot_subset (g := g) (a := a) (U := U ∩ M) ⟨ha,h⟩ hx)
    · exact Or.inr (slot_subset (g := g) (a := a) (U := U \ M) ⟨ha,h⟩ hx)
  refine ⟨?_, isClosed_closure.preimage continuous_subtype_val, ?_⟩
  · apply closure_minimal _ isClosed_closure
    intro x hx
    obtain ⟨a,ha,hx⟩ := Set.mem_iUnion₂.mp hx
    exact slot_subset ha.1 hx
  · have he : (Subtype.val ⁻¹' g.K (U ∩ M) : Set (g.K U)) =
        (Subtype.val ⁻¹' g.K (U \ M))ᶜ := by
      ext x
      exact ⟨fun h => Set.disjoint_left.mp hd h, fun h => (cover x.property).resolve_right h⟩
    rw [he]
    exact (isClosed_closure.preimage continuous_subtype_val).isOpen_compl

end HTRange.S
