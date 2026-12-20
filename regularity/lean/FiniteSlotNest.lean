import FiniteSlotRooms

/-!
# Countably many nested families of cuts around the same compact set
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Set Filter Topology

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {D V W : Rooms I E} {k l : ℕ}

lemma Rooms.enclosed.trans (h : V.enclosed W) (e : W.enclosed D) : V.enclosed D :=
  fun i => (h i).trans (subset_closure.trans (e i))

lemma Rooms.enclosed.of_total (h : V.enclosed D) (e : W.enclosed D)
    (f : closure V.total ⊆ W.total) : V.enclosed W := by
  intro i x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (f (closure_mono (V.into i) hx))
  by_cases he : j = i
  · exact he ▸ hj
  exact (disjoint_left.mp (D.separate j i he) (e j (subset_closure hj)) (h i hx)).elim

structure Nest (D : Rooms I E) (K : Set E) where
  room : ℕ → Rooms I E
  compact : ∀ k, IsCompact (closure (room k).total)
  inside : ∀ k, (room k).enclosed D
  step : ∀ k, (room k).enclosed (room (k+1))
  begin : K ⊆ (room 0).total

namespace Nest

variable (T : Nest D K)

lemma strict (h : k < l) : (T.room k).enclosed (T.room l) := by
  induction l, h using Nat.le_induction with
  | base => exact T.step k
  | succ i _ ih => exact ih.trans (T.step i)

variable [Finite I]

abbrev layer (T : Nest D K) (j : ℕ) := (T.room j).total

lemma inc (h : k < l) : closure (T.layer k) ⊆ T.layer l := (T.strict h).total

lemma mono (h : k ≤ l) : T.layer k ⊆ T.layer l := by
  rcases h.eq_or_lt with rfl | he
  · exact Subset.refl _
  exact subset_closure.trans (T.inc he)

lemma encloses (k : ℕ) : K ⊆ T.layer k := T.begin.trans (T.mono (Nat.zero_le k))

lemma contained (k : ℕ) : closure (T.layer k) ⊆ D.total := (T.inside k).total

theorem exists_nest [FiniteDimensional ℝ E] (hk : IsCompact K) (e : K ⊆ D.total) :
    Nonempty (Nest D K) := by
  let S := {V : Rooms I E // IsCompact (closure V.total) ∧ V.enclosed D}
  have h (V : S) : ∃ W : S, V.val.enclosed W.val := by
    obtain ⟨W,hW,k,f⟩ := D.enlarge V.property.1 V.property.2.total
    exact ⟨⟨W,hW,f⟩,V.property.2.of_total f k⟩
  choose next hn using h
  obtain ⟨V,hV,e₁,e₂⟩ := D.enlarge hk e
  let s : ℕ → S := Nat.rec ⟨V,hV,e₂⟩ (fun _ x => next x)
  exact ⟨⟨fun i => (s i).val,fun i => (s i).property.1,fun i => (s i).property.2,
    fun i => hn (s i),e₁⟩⟩

end Nest
end HaefligerThurston.FiniteSlot
