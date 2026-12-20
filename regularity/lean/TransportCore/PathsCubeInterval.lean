import TransportCore.PathsCubeSerial

/-! One cycle gets a prescribed private interval of fresh positions. -/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Refinement Refinement.Tuples
open scoped Classical

variable {n M w D t : ℕ} {S : Finset (Node Label)} {b : Budget ℕ} {z : Raw ℕ}

def slots (n M w D : ℕ) := (n+2)*width n M w D

def receipt (n M w D t : ℕ) (b : Budget ℕ) : Budget ℕ
  | none => width n M w D
  | some i => if i ≤ M then compareD (n+1)*b (some i)
    else if t ≤ i ∧ i < t+slots n M w D then incidence n D else 0

lemma receipt_bound (v : b ≤ allot w D)
    (h : ∀ v ∈ S, v = put n (recover v.2) → recover v.2 ≤ M)
    (u : S.card ≤ slots n M w D) :
    rate 1 1 (lookup n M t S) (totalCost n M w D (truncate M b)) ≤ receipt n M w D t b := by
  have b' := (truncate_le M b).trans v
  have z := total_bound n M b'
  intro k
  cases k with
  | none => rw [rate_width,one_mul];exact z _
  | some i =>
    rw [receipt,rate_fee,one_mul]
    by_cases e : i ≤ M
    · rw [ite_eq_left e,lookup,ite_eq_left e,Finset.sum_singleton,total_old,truncate,ite_eq_left e]
    rw [ite_eq_right e]
    split
    · have x := Finset.sum_le_sum (s:=lookup n M t S i) (fun j _ => z (some j))
      simp only [allot_fee,Finset.sum_const,smul_eq_mul] at x
      exact x.trans (mul_le_of_le_one_left (Nat.zero_le _) (lookup_small h t i))
    · rename_i r
      have a : lookup n M t S i = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro j hj
        obtain ⟨g,w⟩ := lookup_live h (Nat.lt_of_not_ge e) hj
        have d := orderNo_lt g
        exact r ⟨by omega,by omega⟩
      rw [a,Finset.sum_empty]

theorem private_interval (e : ListCost (Source n M) b z) (v : b ≤ allot w D)
    (a : boundary ℕ z = 0) (ht : M < t) :
    ∃ y, boundary ℕ y = z ∧
      ListCost (Source (n+1) (t+slots n M w D)) (receipt n M w D t b) y := by
  have b' := (truncate_le M b).trans v
  have k := filling_price (truncate_cost e) b' a
  obtain ⟨S,c,r,g⟩ := vertices_used k (fun _ h => le_of_eq (show _ = n+2 from h))
  have l : S.card ≤ slots n M w D :=
    c.trans (Nat.mul_le_mul_left _ (total_bound n M b' none))
  have h : ∀ v ∈ S, v = put n (recover v.2) → recover v.2 ≤ M := by
    intro x hx he
    by_contra t
    have u := r _ hx
    rw [he,total_old,truncate,ite_eq_right t,mul_zero] at u
    exact lt_irrefl _ u
  refine ⟨reindex (book n t S) (filling n M w z),?_,?_⟩
  · rw [← reindex_boundary,filling_eq (e.raise v) a,reindex_comp]
    have u : book n t S ∘ put n = id := funext (book_old n t S)
    rw [u,reindex_id]
  refine (g.map (reindex (book n t S)) (rate 1 1 (lookup n M t S)) ?_).raise
    (receipt_bound v h l)
  intro xs s
  rw [reindex_word]
  apply Paid.single
  · refine ⟨by rw [List.length_map];exact s.1,?_⟩
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact (book_live h ht (s.2 x hx)).2.le.trans (Nat.add_le_add_left l t)
  apply rate_test
  · exact le_rfl
  · exact fun i => ticket_bounded _ (some i)
  intro i hi
  have u : i ∈ xs.map (book n t S) := by
    by_contra ne
    exact hi (by rw [charge,ticket_fee,ite_eq_right ne])
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp u
  exact ⟨_,(book_live h ht (s.2 _ hx)).1,hx⟩

end FiniteOrderTools.Paths.Cube
