import Range.SRaw
import Range.SSideAux

/-! The signed side operator on tagged tuples has square zero. -/

noncomputable section
namespace HTRange.S
open FiniteOrderTools.Refinement.Tuples

variable {p : ℕ}

/-- Switching insertion order leaves each time tag unchanged. -/
theorem ins_swap (B : ℕ) (i j : Fin (p+1)) (h : i ≤ j) (e f : ℕ) :
    ins B i.castSucc e ∘ ins B j f = ins B j.succ f ∘ ins B i e := by
  funext a
  exact Prod.ext rfl (insert_swap i j h (e * B^a.1) (f * B^a.1) a.2)

private def piece (B : ℕ) (i : Fin (p+1)) : Raw (Addr p) →+ Raw (Addr (p+1)) :=
  reindex (ins B i 1) - reindex (ins B i 0)

private theorem piece_swap (B : ℕ) (i j : Fin (p+1)) (h : i ≤ j) (z : Raw (Addr p)) :
    piece B i.castSucc (piece B j z) = piece B j.succ (piece B i z) := by
  simp only [piece, AddMonoidHom.sub_apply, map_sub, reindex_comp, ins_swap B i j h]
  abel

private theorem side_sum (B p : ℕ) (z : Raw (Addr p)) :
    side B p z = ∑ i : Fin (p+1), (-1 : ℤ)^i.val • piece B i z := rfl

@[simp] theorem side_sq (B p : ℕ) (z : Raw (Addr p)) :
    side B (p+1) (side B p z) = 0 := by
  rw [side_sum, side_sum]
  simp only [map_sum, map_zsmul, Finset.smul_sum]
  refine side_sum_cancel (n := p+1) (fun i j =>
    (-1 : ℤ)^i.val • ((-1 : ℤ)^j.val • piece B i (piece B j z))) ?_
  intro i j hij
  rw [piece_swap B i j hij, Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, smul_comm ((-1 : ℤ)^j.val) ((-1 : ℤ)^i.val), add_neg_cancel]

@[simp] theorem side_empty (B p : ℕ) : side B p (word []) = 0 := by
  simp [side_apply]

@[simp] theorem boundary_side (B p : ℕ) (z : Raw (Addr p)) :
    boundary _ (side B p z) = side B p (boundary _ z) := by
  simp only [side_apply, map_sum, map_zsmul, map_sub, reindex_boundary]

end HTRange.S
