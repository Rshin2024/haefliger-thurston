import Range.SRaw

/-! Counting the unique interior origin satisfying a predicate in a finite depth window. -/

namespace HTRange.S
open scoped Classical

variable {p B : ℕ}

theorem origin_interior (m : ℕ) (x : Fin p → Fin (B^m)) :
    InteriorAddr B (origin m x) := fun i => (x i).isLt

theorem origin_inj (m : ℕ) : Function.Injective (origin (p := p) (B := B) m) := by
  intro x y h
  funext i
  exact Fin.ext (congrFun (congrArg Prod.snd h) i)

theorem exists_origin {a : Addr p} (ha : InteriorAddr B a) :
    ∃ x : Fin p → Fin (B^a.1), origin a.1 x = a :=
  ⟨fun i => ⟨a.2 i, ha i⟩, rfl⟩

theorem sum_origin (M : ℕ) (P : Addr p → Prop) (c : ℤ)
    (huniq : ∀ a b, P a → P b → a = b) :
    (∑ m ∈ Finset.range M, ∑ x : Fin p → Fin (B^m), if P (origin m x) then c else 0) =
      if ∃ a : Addr p, a.1 < M ∧ InteriorAddr B a ∧ P a then c else 0 := by
  by_cases h : ∃ a : Addr p, a.1 < M ∧ InteriorAddr B a ∧ P a
  · rw [ite_eq_left h]
    obtain ⟨a, hm, hi, hp⟩ := h
    obtain ⟨x, hx⟩ := exists_origin hi
    have hpx : P (origin a.1 x) := hx.symm ▸ hp
    rw [Finset.sum_eq_single_of_mem a.1 (Finset.mem_range.mpr hm)]
    · rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
      · exact ite_eq_left hpx
      · intro y _ hy
        exact ite_eq_right fun hpy => hy (origin_inj _ (huniq _ _ hpy hpx))
    · intro m _ hne
      apply Finset.sum_eq_zero
      intro y _
      exact ite_eq_right fun hpy => hne (congrArg Prod.fst (huniq _ _ hpy hp))
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro m hm
    apply Finset.sum_eq_zero
    intro x _
    exact ite_eq_right fun hp => h ⟨origin m x, Finset.mem_range.mp hm, origin_interior m x, hp⟩

end HTRange.S
