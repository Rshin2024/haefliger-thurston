import Range.SRaw
import Range.TJoin
import Mathlib.Logic.Equiv.Fin.Basic

/-! Splitting a lattice address into a coarse address and its last digit. -/

noncomputable section
namespace HTRange.S
open FiniteOrderTools.Refinement.Tuples

theorem tile_zero (B p : ℕ) (z : Raw (Addr p)) : tile B 0 p z = z := by
  have origin_eq (x : Fin p → Fin (B^0)) : origin 0 x = 0 := by
    refine Prod.ext rfl ?_
    funext i
    change (x i).val = 0
    have hx : (x i).val < 1 := (x i).isLt.trans_eq (pow_zero B)
    omega
  have he : join B (0 : Addr p) = id := funext (zero_join B)
  simp only [tile_apply, origin_eq, he, reindex_id, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, pow_zero, one_pow, one_smul]

private def gridEquiv (B m p : ℕ) (hB : 0 < B) :
    ((Fin p → Fin (B^m)) × (Fin p → Fin (B^1))) ≃ (Fin p → Fin (B^(m+1))) where
  toFun z i := (finProdFinEquiv (z.1 i, z.2 i)).cast (pow_add B m 1).symm
  invFun x := (fun i => ⟨(x i).val / B^1,
    (Nat.div_lt_iff_lt_mul (pow_pos hB 1)).mpr (by rw [← pow_add]; exact (x i).isLt)⟩,
    fun i => ⟨(x i).val % B^1, Nat.mod_lt _ (pow_pos hB 1)⟩)
  left_inv z := by
    apply Prod.ext
    · funext i
      apply Fin.ext
      change ((z.2 i).val + B^1 * (z.1 i).val) / B^1 = (z.1 i).val
      rw [Nat.add_mul_div_left _ _ (pow_pos hB 1), Nat.div_eq_of_lt (z.2 i).isLt, zero_add]
    · funext i
      apply Fin.ext
      change ((z.2 i).val + B^1 * (z.1 i).val) % B^1 = (z.2 i).val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (z.2 i).isLt]
  right_inv x := by
    funext i
    apply Fin.ext
    exact Nat.mod_add_div _ _

private lemma grid_origin (B m p : ℕ) (hB : 0 < B)
    (x : Fin p → Fin (B^m)) (y : Fin p → Fin (B^1)) :
    origin (m+1) (gridEquiv B m p hB (x,y)) = join B (origin m x) (origin 1 y) := by
  refine Prod.ext rfl ?_
  funext i
  exact Nat.add_comm (y i).val (B^1 * (x i).val)

theorem tile_succ (B m p : ℕ) (hB : 0 < B) (z : Raw (Addr p)) :
    tile B (m+1) p z = tile B m p (tile B 1 p z) := by
  rw [tile_apply, ← Equiv.sum_comp (gridEquiv B m p hB)
    (fun x => reindex (join B (origin (m+1) x)) z), Fintype.sum_prod_type, tile_apply, tile_apply]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [grid_origin, reindex_comp]
  have he : join B (join B (origin m x) (origin 1 y)) =
      join B (origin m x) ∘ join B (origin 1 y) :=
    funext (join_assoc B (origin m x) (origin 1 y))
  rw [he]

end HTRange.S
