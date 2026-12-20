import Range.SSide
import Range.STile

/-! # Augmented boundary formulas for the cube and two-height prism -/
noncomputable section
namespace HTRange.S
open FiniteOrderTools.Refinement.Tuples

theorem boundary_Q_zero (B : ℕ) : boundary _ (Q B 0) = word [] := by
  simp [Q, faces_cons]

theorem boundary_Q (B p : ℕ) :
    boundary _ (Q B (p+1)) = side B p (Q B p) := by
  induction p with
  | zero =>
    rw [Q.eq_2, boundary_prepend, boundary_side, boundary_Q_zero, side_empty, map_zero, sub_zero]
  | succ p ih =>
    rw [Q.eq_2, boundary_prepend, boundary_side, ih, side_sq, map_zero, sub_zero]

private theorem tile_empty_zero (B : ℕ) : tile B 1 0 (word []) = word [] := by
  simp [tile_apply]

theorem boundary_W_zero (B : ℕ) :
    boundary _ (W B 0) = Q B 0 - tile B 1 0 (Q B 0) := by
  rw [W, boundary_prepend, map_sub (boundary _), boundary_tile, boundary_Q_zero,
    tile_empty_zero, sub_self, map_zero, sub_zero]

theorem boundary_W (B p : ℕ) :
    boundary _ (W B (p+1)) =
      Q B (p+1) - tile B 1 (p+1) (Q B (p+1)) - side B p (W B p) := by
  induction p with
  | zero =>
    rw [W.eq_2, boundary_prepend]
    simp only [map_sub, boundary_side, boundary_tile, boundary_Q, tile_side,
      boundary_W_zero, sub_self, map_zero, sub_zero]
  | succ p ih =>
    rw [W.eq_2, boundary_prepend]
    simp only [map_sub, boundary_side, boundary_tile, boundary_Q, tile_side,
      ih, side_sq, sub_zero, sub_self, map_zero]

end HTRange.S
