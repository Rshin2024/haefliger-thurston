import Range.SBottomStair
import Range.SCutAux

/-! The sign and support of the staircase in the tagged cube. -/
noncomputable section
namespace HTRange.S
open FiniteOrderTools.Refinement.Tuples
open scoped Classical

variable {p B : ℕ} {X Y : Type}

private theorem read_prepend (x y : X) (v : List X) (z : Raw X) :
    coeff (x :: v) (prepend y z) = if y = x then coeff v z else 0 := by
  by_cases h : y = x
  · rw [ite_eq_left h]
    subst y
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | of w =>
      change coeff (x :: v) (prepend x (word w)) = _
      rw [prepend_word, coeff_word, show FreeAbelianGroup.of w = word w from rfl, coeff_word]
      simp
    | neg _ ih => rw [map_neg, map_neg, map_neg, ih]
    | add _ _ ih ik => rw [map_add, map_add, map_add, ih, ik]
  · rw [ite_eq_right h]
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | of w =>
      change coeff (x :: v) (prepend y (word w)) = _
      rw [prepend_word, coeff_word]
      simp [h]
    | neg _ ih => rw [map_neg, map_neg, ih, neg_zero]
    | add _ _ ih ik => rw [map_add, map_add, ih, ik, add_zero]

private theorem read_embedding (f : X → Y) (hf : Function.Injective f)
    (v : List X) (z : Raw X) :
    coeff (v.map f) (reindex f z) = coeff v z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of w =>
    change coeff (v.map f) (reindex f (word w)) = coeff v (word w)
    simp only [reindex_word, coeff_word, hf.list_map.eq_iff]
  | neg _ ih => rw [map_neg, map_neg, map_neg, ih]
  | add _ _ ih ik => rw [map_add, map_add, map_add, ih, ik]

private theorem ins_inj (B : ℕ) (i : Fin (p+1)) (e : ℕ) :
    Function.Injective (ins B i e) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  refine Prod.ext h1 ?_
  have he := congrArg Prod.snd h
  simp only [ins, Fin.insertNth_inj] at he
  exact he.2

private theorem read_input (B : ℕ) (i : Fin (p+1)) (e : ℕ)
    (v : Fin (p+1) → Addr (p+1)) (z : Raw (Addr p))
    (h : coeff (List.ofFn v) (reindex (ins B i e) z) ≠ 0) :
    ∃ w : Fin (p+1) → Addr p, coeff (List.ofFn w) z ≠ 0 ∧
      ∀ j, v j = ins B i e (w j) := by
  obtain ⟨l, hl⟩ : ∃ l, List.map (ins B i e) l = List.ofFn v := by
    by_contra! hn
    exact h (coeff_reindex_miss _ _ hn _)
  have hlen : l.length = p+1 := by simpa using congrArg List.length hl
  obtain ⟨w, rfl⟩ := FiniteOrderTools.AffinePlot.Stairs.vector_of_length l hlen
  refine ⟨w, ?_, ?_⟩
  · rw [← hl, read_embedding _ (ins_inj _ _ _)] at h
    exact h
  · rw [List.map_ofFn] at hl
    exact fun j => congrFun (List.ofFn_injective hl.symm) j

theorem coeff_Q_succ {v : Fin (p+2) → Addr (p+1)}
    (h : coeff (List.ofFn v) (Q B (p+1)) ≠ 0) :
    v 0 = 0 ∧ ∃ (i : Fin (p+1)) (e : ℕ) (w : Fin (p+1) → Addr p),
      e ≤ 1 ∧ coeff (List.ofFn w) (Q B p) ≠ 0 ∧ ∀ j, v j.succ = ins B i e (w j) := by
  rw [Q, List.ofFn_succ, read_prepend] at h
  split at h
  · rename_i hz
    refine ⟨hz.symm, ?_⟩
    rw [side_apply, map_sum] at h
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [map_zsmul, map_sub] at hi
    by_cases hu : coeff (List.ofFn (fun j => v j.succ))
        (reindex (ins B i 1) (Q B p)) = 0
    · have hl : coeff (List.ofFn (fun j => v j.succ))
          (reindex (ins B i 0) (Q B p)) ≠ 0 := by
        intro hl
        rw [hu, hl, sub_zero, smul_zero] at hi
        exact hi rfl
      obtain ⟨w, hw, heq⟩ := read_input _ _ _ _ _ hl
      exact ⟨i, 0, w, zero_le_one, hw, heq⟩
    · obtain ⟨w, hw, heq⟩ := read_input _ _ _ _ _ hu
      exact ⟨i, 1, w, le_rfl, hw, heq⟩
  · exact (h rfl).elim

@[simp] theorem ins_stair (B : ℕ) (j : Fin (p+1)) :
    ins B 0 1 (stair p j) = stair (p+1) j.succ := by
  rw [stair_succ]
  simp only [ins, stair_time, pow_zero, one_mul, Fin.insertNth_zero']

private theorem stair_forces_side (i : Fin (p+1)) (e : ℕ) (z : Raw (Addr p))
    (h : coeff (List.ofFn (fun j : Fin (p+1) => stair (p+1) j.succ))
          (reindex (ins B i e) z) ≠ 0) : i = 0 ∧ e = 1 := by
  obtain ⟨w, _, hcoord⟩ := read_input _ _ _ _ _ h
  have dig (j : Fin (p+1)) : (stair (p+1) j.succ).2 i = e := by
    have ht := congrArg Prod.fst (hcoord j)
    change (stair (p+1) j.succ).1 = (w j).1 at ht
    rw [stair_time] at ht
    rw [hcoord, ins]
    simp only [Fin.insertNth_apply_same, ← ht, pow_zero, mul_one]
  have he := dig (Fin.last p)
  rw [Fin.succ_last, stair_last] at he
  have hi := dig 0
  rw [stair_coord, ← he] at hi
  split at hi
  · rename_i hlt
    exact ⟨Fin.ext (by simpa using hlt), he.symm⟩
  · exact (Nat.zero_ne_one hi).elim

theorem coeff_Q_stair (B p : ℕ) : coeff (List.ofFn (stair p)) (Q B p) = 1 := by
  induction p with
  | zero =>
    rw [Q, List.ofFn_succ, List.ofFn_zero, coeff_word, stair_zero]
    exact ite_eq_left rfl
  | succ p ih =>
    rw [Q, List.ofFn_succ, stair_zero, read_prepend,
      ite_eq_left (show (0 : Addr (p+1)) = (0,0) from rfl), side_apply, map_sum]
    rw [Finset.sum_eq_single 0]
    · rw [map_zsmul, map_sub, Fin.val_zero, pow_zero, one_smul]
      have hl : coeff (List.ofFn (fun j : Fin (p+1) => stair (p+1) j.succ))
          (reindex (ins B 0 0) (Q B p)) = 0 := by
        by_contra h
        exact Nat.zero_ne_one (stair_forces_side _ _ _ h).2
      rw [hl, sub_zero]
      have he : List.ofFn (fun j : Fin (p+1) => stair (p+1) j.succ) =
          (List.ofFn (stair p)).map (ins B 0 1) := by
        rw [List.map_ofFn]
        exact congrArg List.ofFn (funext fun j => (ins_stair B j).symm)
      rw [he, read_embedding _ (ins_inj _ _ _), ih]
    · intro i _ hi
      rw [map_zsmul, map_sub]
      have h (e : ℕ) : coeff (List.ofFn (fun j : Fin (p+1) => stair (p+1) j.succ))
          (reindex (ins B i e) (Q B p)) = 0 := by
        by_contra h'
        exact hi (stair_forces_side _ _ _ h').1
      rw [h, h, sub_zero, smul_zero]
    · simp

end HTRange.S

