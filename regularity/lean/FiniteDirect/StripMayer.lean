import FiniteDirect.StripUnion

/-!
# A finite family of gaps

Singletons must fill cycles through N. For all larger nonempty
intersections it suffices to have fillers through N-1, independently
of the number of gaps in the intersection.
-/
noncomputable section
namespace FiniteOrderTools.Strip
open scoped Classical

variable {X : Obj} {α : Type} {N : ℕ}

namespace Part

lemma any_insert (P : α → Part X) (i : α) (S : Finset α) :
    any P (insert i S) = (P i).union (any P S) := by
  apply Part.ext
  intro k x
  simp only [any,union,Finset.exists_mem_insert]

lemma inter_any (P : α → Part X) (i : α) (S : Finset α) :
    (P i).inter (any P S) = any (fun j => (P i).inter (P j)) S := by
  apply Part.ext
  intro k x
  constructor
  · rintro ⟨h,j,hj,e⟩
    exact ⟨j,hj,h,e⟩
  · rintro ⟨j,hj,h,e⟩
    exact ⟨h,j,hj,e⟩

lemma all_pair (P : α → Part X) (i j : α) :
    (P i).inter (P j) = all P {i,j} := by
  apply Part.ext
  intro k x
  simp [inter,all]

lemma all_inter (P : α → Part X) (i : α) (S : Finset α) (h : S.Nonempty) :
    all (fun j => (P i).inter (P j)) S = all P (insert i S) := by
  apply Part.ext
  intro k x
  obtain ⟨a,ha⟩ := h
  simp only [all,inter,Finset.forall_mem_insert]
  exact ⟨fun e => ⟨(e a ha).1,fun j hj => (e j hj).2⟩,fun e j hj => ⟨e.1,e.2 j hj⟩⟩

theorem mayer (P : α → Part X) (S : Finset α) (h : X.Reduced) {N : ℕ}
    (single : ∀ i ∈ S, Acyclic (P i).obj N)
    (multi : ∀ T ⊆ S, 2 ≤ T.card → Acyclic (all P T).obj (N-1)) :
    (any P S).AcyclicOn N := by
  induction S using Finset.induction_on generalizing P N with
  | empty =>
    intro p _ z hz _
    have e : z = 0 := by
      apply Finsupp.support_eq_empty.mp
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨i,hi,_⟩ := hz x hx
      exact Finset.notMem_empty _ hi
    exact ⟨0,support_zero _ _,(map_zero _).trans e.symm⟩
  | @insert i S hi ih =>
    have s := Finset.subset_insert i S
    rw [any_insert]
    refine AcyclicOn.union (acyclic_iff.mpr (single i (Finset.mem_insert_self ..)))
      (ih P (fun j hj => single _ (s hj)) (fun T ht => multi T (ht.trans s))) ?_ h
    rw [inter_any]
    apply ih
    · intro j hj
      rw [all_pair]
      apply multi
      · exact Finset.insert_subset_insert i (Finset.singleton_subset_iff.mpr hj)
      · have e : i ≠ j := fun h => hi (h.symm ▸ hj)
        simp [e]
    · intro T hT e
      rw [all_inter P i T (Finset.card_pos.mp (by omega))]
      have hc : 2 ≤ (insert i T).card :=
        e.trans (Finset.card_le_card (Finset.subset_insert _ _))
      exact (multi _ (Finset.insert_subset_insert i hT) hc).mono (Nat.sub_le _ _)

end Part
end FiniteOrderTools.Strip
