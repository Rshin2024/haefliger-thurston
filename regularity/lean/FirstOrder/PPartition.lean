import FirstOrder.PMatrix

namespace HTFirst.Horizontal
open FiniteOrderTools.Assembly

/-- The non-loop edges split into finitely many classes on which each
endpoint map is injective. Loops need no incidence bound since their row is zero. -/
theorem edge_partition {T : Type} (D : Horizontal T) {E : Set T} {s t : T → T}
    (edges : ∀ e ∈ E, D.deg e = 1 ∧
      D.row e = Finsupp.single (t e) 1 - Finsupp.single (s e) 1) :
    ∃ k : ℕ, ∃ c : T → Fin k, ∀ i,
      Set.InjOn s {e | e ∈ E ∧ t e ≠ s e ∧ c e = i} ∧
      Set.InjOn t {e | e ∈ E ∧ t e ≠ s e ∧ c e = i} := by
  obtain ⟨N, hN, _⟩ := D.bound
  let S := {e | e ∈ E ∧ t e ≠ s e}
  have inc : Incidence (fun e u => D.row e u ≠ 0) S N :=
    fun u => ⟨D.incoming u, hN u, fun e _ => D.covers e u⟩
  have hs : ∀ e ∈ S, D.row e (s e) ≠ 0 := by
    rintro e ⟨he, hne⟩
    rw [(edges e he).2, Finsupp.sub_apply, Finsupp.single_eq_of_ne hne.symm,
      Finsupp.single_eq_same]
    decide
  have ht : ∀ e ∈ S, D.row e (t e) ≠ 0 := by
    rintro e ⟨he, hne⟩
    rw [(edges e he).2, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne]
    decide
  obtain ⟨c, hc⟩ := inc.matchings s t id id hs ht (fun _ => ())
  let index := Fintype.equivFin (Fin (N + 1) × Fin (N + 1) × Unit)
  refine ⟨_, fun e => index (c e), ?_⟩
  intro i
  have sub : {e | e ∈ E ∧ t e ≠ s e ∧ index (c e) = i} ⊆
      S ∩ fiber c (index.symm i) := by
    rintro e ⟨he, hne, hi⟩
    exact ⟨⟨he, hne⟩, index.eq_symm_apply.mpr hi⟩
  exact ⟨(hc (index.symm i)).1.mono sub, (hc (index.symm i)).2.1.mono sub⟩

end HTFirst.Horizontal
