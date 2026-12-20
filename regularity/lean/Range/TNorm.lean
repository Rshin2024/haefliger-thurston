import Range.TJoin

/-! Canonical normalization of nonempty lists of grid addresses. -/

noncomputable section
namespace HTRange
variable {p B k : ℕ}

theorem anchor_fst_le (B : ℕ) (V : Fin (k+1) → Addr p) (v : Fin (k+1)) :
    (anchor B V).1 ≤ (V v).1 :=
  Finset.inf'_le (fun w => (V w).1) (Finset.mem_univ v)

theorem anchor_snd_le (hB : 0 < B) (V : Fin (k+1) → Addr p)
    (v : Fin (k+1)) (i : Fin p) :
    B^((V v).1 - (anchor B V).1) * (anchor B V).2 i ≤ (V v).2 i := by
  rw [Nat.mul_comm]
  apply (Nat.le_div_iff_mul_le (pow_pos hB _)).mp
  exact Finset.inf'_le (fun w => (V w).2 i / B^((V w).1 - (anchor B V).1))
    (Finset.mem_univ v)

private theorem anchor_inf_add (c : ℕ) (f : Fin (k+1) → ℕ) :
    Finset.univ.inf' Finset.univ_nonempty (fun v => c + f v) =
      c + Finset.univ.inf' Finset.univ_nonempty f := by
  apply le_antisymm
  · obtain ⟨v, hv, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    rw [he]
    exact Finset.inf'_le (fun w => c + f w) hv
  · obtain ⟨v, hv, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun v => c + f v)
    rw [he]
    exact Nat.add_le_add_left (Finset.inf'_le f hv) c

theorem anchor_join (hB : 0 < B) (a : Addr p) (V : Fin (k+1) → Addr p) :
    anchor B (fun v => join B a (V v)) = join B a (anchor B V) := by
  have hd : (anchor B (fun v => join B a (V v))).1 = a.1 + (anchor B V).1 :=
    anchor_inf_add a.1 (fun v => (V v).1)
  refine Prod.ext hd ?_
  funext i
  have he (v : Fin (k+1)) :
      (join B a (V v)).2 i / B^((join B a (V v)).1 -
        (anchor B (fun w => join B a (V w))).1) =
        B^(anchor B V).1 * a.2 i + (V v).2 i / B^((V v).1 - (anchor B V).1) := by
    rw [hd]
    simp only [join, Nat.add_sub_add_left]
    have hp : B^(V v).1 = B^((V v).1 - (anchor B V).1) * B^(anchor B V).1 := by
      rw [← pow_add, Nat.sub_add_cancel (anchor_fst_le B V v)]
    rw [hp, Nat.mul_assoc, Nat.mul_add_div (pow_pos hB _)]
  exact (congrArg (Finset.univ.inf' Finset.univ_nonempty) (funext he)).trans
    (anchor_inf_add (B^(anchor B V).1 * a.2 i)
      (fun v => (V v).2 i / B^((V v).1 - (anchor B V).1)))

theorem join_anchor_normalize (hB : 0 < B) (V : Fin (k+1) → Addr p) (v : Fin (k+1)) :
    join B (anchor B V) (normalize B V v) = V v := by
  refine Prod.ext (Nat.add_sub_of_le (anchor_fst_le B V v)) ?_
  funext i
  exact Nat.add_sub_of_le (anchor_snd_le hB V v i)

theorem normalize_of_anchor_eq_zero (V : Fin (k+1) → Addr p) (h : anchor B V = 0) :
    normalize B V = V := by
  funext v
  simp [normalize, h]

theorem anchor_normalize (hB : 0 < B) (V : Fin (k+1) → Addr p) :
    anchor B (normalize B V) = 0 := by
  apply join_left_cancel B (anchor B V)
  rw [← anchor_join hB, join_zero]
  exact congrArg (anchor B) (funext (join_anchor_normalize hB V))

theorem normalize_join (hB : 0 < B) (a : Addr p) (V : Fin (k+1) → Addr p) :
    normalize B (fun v => join B a (V v)) = normalize B V := by
  funext v
  apply join_left_cancel B (anchor B (fun w => join B a (V w)))
  rw [join_anchor_normalize hB, anchor_join hB, join_assoc, join_anchor_normalize hB]

theorem anchor_eq_zero_of_eq_zero (hB : 0 < B) (V : Fin (k+1) → Addr p)
    {v : Fin (k+1)} (hv : V v = 0) : anchor B V = 0 := by
  have hd := anchor_fst_le B V v
  rw [hv] at hd
  refine Prod.ext (Nat.eq_zero_of_le_zero hd) ?_
  funext i
  have hs := anchor_snd_le hB V v i
  rw [hv] at hs
  simpa using hs

end HTRange
