import Range.SRaw
import Mathlib.Algebra.BigOperators.Fin

/-! Tiling preserves the signed outside faces of the tagged grid. -/

noncomputable section
namespace HTRange.S
open FiniteOrderTools.Refinement.Tuples

private lemma sum_split {G : Type} [AddCommMonoid G] {p N : ℕ} (i : Fin (p+1))
    (f : (Fin (p+1) → Fin N) → G) :
    ∑ x, f x = ∑ u : Fin p → Fin N, ∑ j : Fin N, f (i.insertNth j u) := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Fin N) i) f,
    Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private lemma sum_telescope {G : Type} [AddCommGroup G] (f : ℕ → G) (N : ℕ) :
    ∑ j : Fin N, (f (j.val + 1) - f j.val) = f N - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1) - f j), Finset.sum_range_sub]

variable {p : ℕ}

/-- Cut at integer offset r, retaining each vertex's original scale exponent. -/
private def wall (B m : ℕ) (i : Fin (p+1)) (x : Fin p → Fin (B^m))
    (r : ℕ) (w : Addr p) : Addr (p+1) :=
  (m + w.1, i.insertNth (r * B^w.1) (fun j => B^w.1 * (x j).val + w.2 j))

private lemma tile_insert (B m : ℕ) (i : Fin (p+1)) (x : Fin p → Fin (B^m))
    (j : Fin (B^m)) (e : ℕ) :
    join B (origin m (i.insertNth j x)) ∘ ins B i e = wall B m i x (j.val + e) := by
  funext w
  refine Prod.ext rfl ?_
  funext l
  cases l using Fin.succAboveCases i
  · simp only [Function.comp_apply, join, origin, ins, wall, Fin.insertNth_apply_same]
    rw [Nat.add_mul, Nat.mul_comm (j.val)]
  · simp only [Function.comp_apply, join, origin, ins, wall, Fin.insertNth_apply_succAbove]

private lemma insert_tile (B m : ℕ) (i : Fin (p+1)) (x : Fin p → Fin (B^m))
    (e : ℕ) :
    ins B i e ∘ join B (origin m x) = wall B m i x (e * B^m) := by
  funext w
  refine Prod.ext rfl ?_
  simp only [Function.comp_apply, ins, join, origin, wall, pow_add, Nat.mul_assoc]

/-- The contributions on the two sides of a single axis cancel at every internal wall. -/
private lemma tile_coordinate (B m : ℕ) (i : Fin (p+1)) (z : Raw (Addr p)) :
    tile B m (p+1) (reindex (ins B i 1) z - reindex (ins B i 0) z) =
      reindex (ins B i 1) (tile B m p z) - reindex (ins B i 0) (tile B m p z) := by
  rw [tile_apply, tile_apply, map_sum, map_sum, ← Finset.sum_sub_distrib, sum_split i]
  refine Finset.sum_congr rfl ?_
  intro x _
  simp only [map_sub, reindex_comp, tile_insert, insert_tile, Nat.add_zero, Nat.one_mul, Nat.zero_mul]
  exact sum_telescope (fun r => reindex (wall B m i x r) z) (B^m)

/-- Tiling and taking the signed upper-minus-lower faces commute on all raw tuples. -/
theorem tile_side (B m p : ℕ) (z : Raw (Addr p)) :
    tile B m (p+1) (side B p z) = side B p (tile B m p z) := by
  simp only [side_apply, map_sum, map_zsmul, tile_coordinate]

end HTRange.S
