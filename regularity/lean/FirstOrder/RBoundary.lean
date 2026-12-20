import FirstOrder.RDel

/-! Coefficients and square of the horizontal boundary.
The positional and time parts anticommute because one deletion
changes the exponent of the time sign by exactly one. -/
noncomputable section
namespace HTFirst.R
open Finsupp
open scoped Classical

namespace Key

lemma hor_apply (a b : Key) :
    a.hor b = if a.i = b.i ∧ a.h = b.h then del a.l b.l else 0 := by
  by_cases h : a.i = b.i ∧ a.h = b.h
  · rw [ite_eq_left h]
    have e : loc a.i a.h b.l = b := by rw [h.1, h.2]; rfl
    exact (congrArg a.hor e.symm).trans (embDomain_apply_self _ _ _)
  · rw [ite_eq_right h]
    apply embDomain_of_notMem_range
    rintro ⟨m, rfl⟩
    exact h ⟨rfl, rfl⟩

lemma tim_apply (a b : Key) :
    a.tim b = if a.h = true ∧ b.h = false ∧ a.l = b.l ∧ a.l ≠ [] then
      (-1 : ℤ) ^ (a.l.length - 1) *
        ((if b.i = a.i then 1 else 0) - (if b.i = a.i + 1 then 1 else 0))
    else 0 := by
  by_cases h : a.h = true ∧ a.l ≠ []
  · rw [tim, ite_eq_left h, smul_apply, smul_eq_mul, sub_apply, single_apply, single_apply]
    rcases b with ⟨j,m,k⟩
    by_cases e : a.l = m
    · subst m
      cases k <;> simp [h.1, h.2, eq_comm]
    · simp [e]
  · rw [tim, ite_eq_right h, zero_apply, ite_eq_right]
    exact fun e => h ⟨e.1, e.2.2.2⟩

lemma bd_apply (a b : Key) : a.bd b = a.hor b + a.tim b := rfl

/-- Evaluation of a row against a column of integer coefficients. -/
private def rowEval (v : Key → ℤ) : (Key →₀ ℤ) →+ ℤ :=
  liftAddHom fun b => AddMonoidHom.mulRight (v b)

private lemma rowEval_add (u v : Key → ℤ) (p : Key →₀ ℤ) :
    rowEval (fun b => u b + v b) p = rowEval u p + rowEval v p := by
  simp only [rowEval, liftAddHom_apply, AddMonoidHom.mulRight_apply, Finsupp.sum,
    mul_add, Finset.sum_add_distrib]

private lemma rowEval_hor (v : Key → ℤ) (a : Key) :
    rowEval v a.hor =
      ∑ m ∈ (del a.l).support, del a.l m * v ⟨a.i,m,a.h⟩ := by
  rw [rowEval, liftAddHom_apply, hor, sum_embDomain]
  rfl

private lemma rowEval_tim (v : Key → ℤ) (a : Key) :
    rowEval v a.tim = if a.h = true ∧ a.l ≠ [] then
      (-1 : ℤ) ^ (a.l.length - 1) * (v ⟨a.i,a.l,false⟩ - v ⟨a.i+1,a.l,false⟩)
    else 0 := by
  unfold tim
  split
  · rw [map_zsmul, map_sub, rowEval, liftAddHom_apply_single, liftAddHom_apply_single,
      AddMonoidHom.mulRight_apply, AddMonoidHom.mulRight_apply, one_mul, one_mul, smul_eq_mul]
  · exact map_zero _

/-- Time incidence without the positional sign or the list check. -/
private def crossing (a c : Key) : ℤ :=
  if a.h = true ∧ c.h = false then
    (if c.i = a.i then 1 else 0) - (if c.i = a.i + 1 then 1 else 0)
  else 0

private lemma hor_hor (a c : Key) :
    rowEval (fun b => b.hor c) a.hor = 0 := by
  rw [rowEval_hor]
  by_cases e : a.i = c.i ∧ a.h = c.h
  · simpa only [hor_apply, ite_eq_left e] using del_square a.l c.l
  · simp [hor_apply, e]

private lemma hor_tim (a c : Key) :
    rowEval (fun b => b.tim c) a.hor =
      (-1 : ℤ) ^ (c.l.length - 1) * (del a.l c.l * crossing a c) := by
  rw [rowEval_hor, Finset.sum_eq_single c.l]
  · by_cases e : c.l = []
    · simp [e]
    · have T : (⟨a.i,c.l,a.h⟩ : Key).tim c =
          (-1 : ℤ) ^ (c.l.length - 1) * crossing a c := by
        simp [tim_apply, e, crossing, mul_ite]
      rw [T, mul_left_comm]
  · intro m _ hm
    simp [tim_apply, hm]
  · intro h
    rw [notMem_support_iff.mp h, zero_mul]

private lemma tim_hor (a c : Key) :
    rowEval (fun b => b.hor c) a.tim =
      (-1 : ℤ) ^ (a.l.length - 1) * (del a.l c.l * crossing a c) := by
  rw [rowEval_tim]
  by_cases hz : del a.l c.l = 0
  · simp [hor_apply, hz]
  have hp := (del_spec hz).2.2
  have hn : a.l ≠ [] := List.length_pos_iff.mp (by omega)
  by_cases e : a.h = true
  · cases hc : c.h <;> simp [hor_apply, crossing, e, hn, hc, mul_sub, mul_ite, eq_comm]
  · simp [e, crossing]

private lemma tim_tim (a c : Key) :
    rowEval (fun b => b.tim c) a.tim = 0 := by
  simp [rowEval_tim, tim_apply]

theorem sq (a c : Key) : ∑ b ∈ a.bd.support, a.bd b * b.bd c = 0 := by
  change rowEval (fun b => b.hor c + b.tim c) (a.hor + a.tim) = 0
  rw [map_add, rowEval_add, rowEval_add, hor_hor, hor_tim, tim_hor, tim_tim,
    zero_add, add_zero]
  by_cases hz : del a.l c.l = 0
  · simp [hz]
  obtain ⟨hn, _, hl⟩ := del_spec hz
  have hp := List.length_pos_iff.mpr hn
  have hs : a.l.length - 1 = c.l.length - 1 + 1 := by omega
  rw [hs, pow_succ, mul_neg_one, neg_mul, add_neg_cancel]

end Key
end HTFirst.R
