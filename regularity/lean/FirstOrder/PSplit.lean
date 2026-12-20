import FirstOrder.PMatrix

namespace HTFirst.Horizontal

open FiniteOrderTools.Assembly

/-- Split the gather into finitely many bounded weighted partial reindexings.
Only nonzero entries are selected, so each reindexing has finite fibers. -/
theorem gather_split {T G : Type} [AddCommGroup G] (D : Horizontal T) (x : T → G) :
    ∃ N : ℕ, ∃ s : Fin N → T → Option T, ∃ a : Fin N → T → ℤ,
      (∀ i t, {u | s i u = some t}.Finite) ∧
      (∀ i u, (a i u).natAbs ≤ N) ∧
      D.gather x = ∑ i, fun u => a i u • (s i u).elim 0 x := by
  classical
  obtain ⟨n, hn, ha⟩ := D.bound
  have inc : Incidence (fun t u => D.row t u ≠ 0) Set.univ n :=
    fun u => ⟨D.incoming u, hn u, fun t _ h => D.covers t u h⟩
  obtain ⟨rank, hr⟩ := inc.rank
  let s (i : Fin (n+1)) (u : T) : Option T :=
    if h : ∃ t, D.row t u ≠ 0 ∧ rank u t = i then some h.choose else none
  let a (i : Fin (n+1)) (u : T) := (s i u).elim (0 : ℤ) (fun t => D.row t u)
  refine ⟨n+1, s, a, ?_, ?_, ?_⟩
  · intro i t
    refine (D.row t).support.finite_toSet.subset ?_
    intro u hu
    change s i u = some t at hu
    unfold s at hu
    split at hu
    · rename_i h
      have e := Option.some.inj hu
      subst t
      exact Finsupp.mem_support_iff.mpr h.choose_spec.1
    · contradiction
  · intro i u
    unfold a
    cases s i u with
    | none => exact Nat.zero_le _
    | some t => exact (ha t u).trans (Nat.le_succ n)
  · funext u
    rw [gather_apply, Finset.sum_apply, ← Finset.sum_fiberwise _ (rank u)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold a s
    by_cases h : ∃ t, D.row t u ≠ 0 ∧ rank u t = i
    · rw [dite_eq_left h, Finset.sum_eq_single h.choose]
      · rfl
      · intro t ht hne
        have hi := (Finset.mem_filter.mp ht).2
        by_cases hz : D.row t u = 0
        · rw [hz, zero_smul]
        exact (hne (hr u ⟨Set.mem_univ _, hz⟩ ⟨Set.mem_univ _, h.choose_spec.1⟩
          (hi.trans h.choose_spec.2.symm))).elim
      · intro hn'
        exact (hn' (Finset.mem_filter.mpr
          ⟨D.covers _ _ h.choose_spec.1, h.choose_spec.2⟩)).elim
    · rw [dite_eq_right h]
      change _ = (0 : ℤ) • (0 : G)
      rw [zero_smul]
      refine Finset.sum_eq_zero fun t ht => ?_
      have hz : D.row t u = 0 := by
        by_contra he
        exact h ⟨t, he, (Finset.mem_filter.mp ht).2⟩
      rw [hz, zero_smul]

end HTFirst.Horizontal
