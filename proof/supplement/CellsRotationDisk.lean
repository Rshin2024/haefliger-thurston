import CellsRound
import CellsRotationMatrix

/-! Pull the closed upper hemisphere back to a maximum-norm disk.
The first column detects the height and all non-equatorial directions. -/
noncomputable section
namespace HaefligerThurston.Cells.Rotation

variable {k : ℕ}

/-- Rectangular coordinates of the point after changing norms radially. -/
def coords (t : Cell (k+1)) : Column (k+1) :=
  (EuclideanSpace.equiv (Fin (k+1)) ℝ) (round k t).val

lemma continuous_coords : Continuous (coords (k := k)) :=
  (EuclideanSpace.equiv (Fin (k+1)) ℝ).continuous.comp
    (continuous_subtype_val.comp (round k).continuous)

lemma coords_sq (t : Cell (k+1)) : ∑ i, coords t i ^ 2 = ‖t.val‖ ^ 2 := by
  have hr : ‖(round k t).val‖ = ‖t.val‖ :=
    NormChange.norm_rescale (EuclideanSpace.equiv (Fin (k+1)) ℝ).symm t.val
  rw [← hr, EuclideanSpace.real_norm_sq_eq]
  rfl

lemma coords_injective : Function.Injective (coords (k := k)) := by
  intro t u h
  exact (round k).injective (Subtype.ext ((EuclideanSpace.equiv (Fin (k+1)) ℝ).injective h))

lemma coords_range (x : Column (k+1)) (hx : ∑ i, x i ^ 2 ≤ 1) :
    ∃ t : Cell (k+1), coords t = x := by
  let e := EuclideanSpace.equiv (Fin (k+1)) ℝ
  have h : ‖e.symm x‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, one_pow]
    change ∑ i, (e (e.symm x)) i ^ 2 ≤ 1
    rw [e.apply_symm_apply]
    exact hx
  let v : Extension.Ball k := ⟨e.symm x, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp h⟩
  refine ⟨(round k).symm v, ?_⟩
  rw [coords, (round k).apply_symm_apply]
  exact e.apply_symm_apply x

def height (t : Cell (k+1)) : ℝ := Real.sqrt (1 - ‖t.val‖ ^ 2)

lemma height_nonneg (t : Cell (k+1)) : 0 ≤ height t := Real.sqrt_nonneg _

lemma height_sq (t : Cell (k+1)) : height t ^ 2 = 1 - ‖t.val‖ ^ 2 := by
  have ht : ‖t.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using t.property
  apply Real.sq_sqrt
  exact sub_nonneg.mpr (by simpa only [one_pow] using
    (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr ht)

lemma height_zero (t : Cell (k+1)) : height t = 0 ↔ ‖t.val‖ = 1 := by
  rw [← sq_eq_zero_iff, height_sq, sub_eq_zero, eq_comm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    one_pow]

def axis (t : Cell (k+1)) : Column (k+1+1) := Fin.cons (height t) (coords t)

lemma axis_unit (t : Cell (k+1)) : UnitCol (axis t) := by
  rw [UnitCol, Fin.sum_univ_succ]
  simp only [axis, Fin.cons_zero, Fin.cons_succ, coords_sq, height_sq, sub_add_cancel]

lemma continuous_axis : Continuous (axis (k := k)) := by
  have hh : Continuous (height (k := k)) :=
    (continuous_const.sub (continuous_subtype_val.norm.pow 2)).sqrt
  exact Continuous.finCons (A := fun _ => ℝ) hh continuous_coords

def family (k : ℕ) : C(Cell (k+1), SO (k+1+1)) :=
  ⟨fun t => turn (axis t) (axis_unit t), continuous_turn continuous_axis axis_unit⟩

lemma column_formula (t : Cell (k+1)) :
    column (family k t) = (2 * height t) • axis t - pole (k+1) := by
  rw [show family k t = turn (axis t) (axis_unit t) from rfl, turn_column]
  simp only [axis, Fin.cons_zero]

lemma column_zero (t : Cell (k+1)) :
    column (family k t) 0 = 2 * height t ^ 2 - 1 := by
  rw [column_formula]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, axis, Fin.cons_zero, pole, Pi.single_eq_same]
  ring

lemma column_succ (t : Cell (k+1)) (i : Fin (k+1)) :
    column (family k t) i.succ = (2 * height t) * coords t i := by
  rw [column_formula]
  simp [axis, pole]

lemma side (t : Cell (k+1)) (ht : ‖t.val‖ = 1) : column (family k t) = -pole (k+1) := by
  rw [column_formula, (height_zero t).mpr ht, mul_zero, zero_smul, zero_sub]

lemma same (t u : Cell (k+1)) (h : column (family k t) = column (family k u)) :
    t = u ∨ (‖t.val‖ = 1 ∧ ‖u.val‖ = 1) := by
  have ha := congrFun h 0
  rw [column_zero, column_zero] at ha
  have he : height t = height u :=
    (sq_eq_sq₀ (height_nonneg t) (height_nonneg u)).mp (by linarith)
  by_cases hz : height t = 0
  · exact Or.inr ⟨(height_zero t).mp hz, (height_zero u).mp (he.symm.trans hz)⟩
  left
  apply coords_injective
  funext i
  have hi := congrFun h i.succ
  rw [column_succ, column_succ, ← he] at hi
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hz) hi

end HaefligerThurston.Cells.Rotation
