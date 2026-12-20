import Range.SRaw

/-! Coefficient tests for side faces and words placed at a fixed depth. -/
noncomputable section
namespace HTRange.S
open FiniteOrderTools.Refinement.Tuples
open scoped Classical

variable {p B : ℕ}

/-- Reindexing cannot introduce a word with no preimage, even with repeated vertices. -/
theorem coeff_reindex_miss {X Y : Type} (v : List Y) (f : X → Y)
    (h : ∀ w : List X, w.map f ≠ v) (z : Raw X) :
    coeff v (reindex f z) = 0 := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of w =>
    change coeff v (reindex f (word w)) = 0
    rw [reindex_word, coeff_word, ite_eq_right (h w)]
  | neg _ ih => rw [map_neg, map_neg, ih, neg_zero]
  | add _ _ ih ik => rw [map_add, map_add, ih, ik, add_zero]

/-- An inserted coordinate forces every vertex onto the same outside side. -/
theorem coeff_ins_of_inside (v : List (Addr (p+1))) (hv : ¬Outside B v)
    (i : Fin (p+1)) (e : ℕ) (he : e ≤ 1) (z : Raw (Addr p)) :
    coeff v (reindex (ins B i e) z) = 0 := by
  apply coeff_reindex_miss
  intro w h
  apply hv
  refine ⟨i, e, he, ?_⟩
  intro a ha
  rw [← h] at ha
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
  simp [ins]

theorem coeff_side_of_inside (v : List (Addr (p+1))) (hv : ¬Outside B v)
    (z : Raw (Addr p)) : coeff v (side B p z) = 0 := by
  rw [side_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_zsmul, map_sub, coeff_ins_of_inside v hv i 1 le_rfl,
    coeff_ins_of_inside v hv i 0 zero_le_one, sub_zero, smul_zero]

/-- A single vertex below the cutoff rules out every translate at the cutoff. -/
theorem coeff_tile_of_low (B : ℕ) (v : List (Addr p)) (M : ℕ)
    (low : ∃ a ∈ v, a.1 < M) (z : Raw (Addr p)) :
    coeff v (tile B M p z) = 0 := by
  rw [tile_apply, map_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  apply coeff_reindex_miss
  intro w h
  obtain ⟨a, ha, hlo⟩ := low
  rw [← h] at ha
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
  exact (Nat.not_lt.mpr (Nat.le_add_right M u.1)) hlo

end HTRange.S
