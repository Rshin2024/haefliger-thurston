import Range.SCutAux
import Range.SCube
import Range.STile
import Range.STileIter

/-! The finite prism sum has the initial cube's coefficient at each interior test word
with at least one vertex strictly below the cutoff. -/
noncomputable section
namespace HTRange.S
open FiniteOrderTools.Refinement.Tuples

variable {p B : ℕ}

/-- At an interior word the sides disappear and one prism level contributes
the difference of its two horizontal sections. -/
theorem cut_step (hB : 0 < B) (v : List (Addr (p+1))) (hv : ¬Outside B v) (m : ℕ) :
    coeff v (boundary _ (tile B m (p+1) (W B (p+1)))) =
      coeff v (tile B m (p+1) (Q B (p+1))) -
      coeff v (tile B (m+1) (p+1) (Q B (p+1))) := by
  rw [boundary_tile, boundary_W, map_sub (tile B m (p+1)), map_sub (tile B m (p+1)), tile_side,
    ← tile_succ B m (p+1) hB, map_sub, map_sub, coeff_side_of_inside v hv, sub_zero]

/-- Local incidence is independent of the top truncation. -/
theorem cut (hp : 0 < p) (hB : 2 ≤ B)
    (v : List (Addr p)) (hv : ¬Outside B v) (M : ℕ) (low : ∃ a ∈ v, a.1 < M) :
    coeff v (boundary _ (∑ m ∈ Finset.range M, tile B m p (W B p))) =
      coeff v (Q B p) := by
  cases p with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hp)
  | succ p =>
    let f (m : ℕ) := coeff v (tile B m (p+1) (Q B (p+1)))
    calc
      _ = ∑ m ∈ Finset.range M, (f m - f (m+1)) := by
        rw [map_sum, map_sum]
        exact Finset.sum_congr rfl fun m _ => cut_step (by omega) v hv m
      _ = f 0 - f M := Finset.sum_range_sub' f M
      _ = _ := by
        dsimp only [f]
        rw [tile_zero, coeff_tile_of_low B v M low, sub_zero]

end HTRange.S
