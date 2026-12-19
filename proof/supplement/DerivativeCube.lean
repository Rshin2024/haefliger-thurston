import DerivativePair

/-!
# Cubes and closed cells with their prescribed boundaries

The zero-dimensional cube has empty boundary. All formulas below
work without an assumption that the coordinate set is nonempty.
-/
noncomputable section
namespace HaefligerThurston.DerivativeLift
open scoped Topology unitInterval
open Cells Metric
variable {i : ℕ}

abbrev CubeI (i : ℕ) := Fin i → I

def cell (i : ℕ) : C(CubeI i,Cell i) where
  toFun u := ⟨fun j => 2 * (u j).val - 1,mem_closedBall_zero_iff.mpr
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => by
      rw [Real.norm_eq_abs]; exact Prism.time_bound (u j)))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact (continuous_const.mul (continuous_apply j).subtype_val).sub continuous_const

def cube (i : ℕ) : C(Cell i,CubeI i) where
  toFun z j := ⟨(z.val j + 1)/2,by
    have h := (norm_le_pi_norm z.val j).trans (mem_closedBall_zero_iff.mp z.property)
    rw [Real.norm_eq_abs,abs_le] at h
    constructor <;> linarith [h.1,h.2]⟩
  continuous_toFun := by
    apply continuous_pi
    intro j
    apply Continuous.subtype_mk
    exact (((continuous_apply j).comp continuous_subtype_val).add continuous_const).div_const _

lemma cube_cell (u : CubeI i) : cube i (cell i u) = u := by
  funext j
  apply Subtype.ext
  change (2*(u j).val-1+1)/2 = (u j).val
  ring

lemma cell_cube (z : Cell i) : cell i (cube i z) = z := by
  apply Subtype.ext
  funext j
  change 2*((z.val j+1)/2)-1 = z.val j
  ring

lemma cell_edge (u : CubeI i) (h : u ∈ Cube.boundary (Fin i)) :
    (cell i u).val ∈ sphere (0 : Fin i → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm]
  refine (mem_closedBall_zero_iff.mp (cell i u).property).antisymm ?_
  obtain ⟨j,hj⟩ := h
  apply le_trans _ (norm_le_pi_norm _ j)
  change 1 ≤ ‖2 * (u j).val - 1‖
  rcases hj with e|e <;> rw [e] <;> norm_num

lemma cube_edge (z : Cell i) (h : z.val ∈ sphere (0 : Fin i → ℝ) 1) :
    cube i z ∈ Cube.boundary (Fin i) := by
  rw [mem_sphere_zero_iff_norm] at h
  by_contra ne
  have small : ‖z.val‖ < 1 := by
    refine (pi_norm_lt_iff zero_lt_one).mpr ?_
    intro j
    have a := (norm_le_pi_norm z.val j).trans h.le
    rw [Real.norm_eq_abs,abs_le] at a
    rw [Real.norm_eq_abs,abs_lt]
    constructor
    · apply lt_of_le_of_ne a.1
      intro e
      apply ne
      refine ⟨j,.inl (Subtype.ext ?_)⟩
      change (z.val j + 1)/2 = 0
      linarith
    · apply lt_of_le_of_ne a.2
      intro e
      apply ne
      refine ⟨j,.inr (Subtype.ext ?_)⟩
      change (z.val j + 1)/2 = 1
      linarith
  exact small.ne h

end HaefligerThurston.DerivativeLift
