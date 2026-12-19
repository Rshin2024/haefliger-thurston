import CellsSumBlocks
import GermPathLift
import Mathlib.Tactic.Linarith

/-! The zero-dimensional sphere consists of the two ends of the one-cell. -/
noncomputable section
namespace HaefligerThurston.Cells
open scoped unitInterval Topology
open Metric

private lemma norm_line (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  rw [← Real.norm_eq_abs]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_) (norm_le_pi_norm x 0)
  intro i
  rw [Subsingleton.elim i 0]

private def leftEnd : Skin 1 :=
  ⟨fun _ => -1,by rw [mem_sphere_zero_iff_norm,norm_line]; simp⟩

private def rightEnd : Skin 1 :=
  ⟨fun _ => 1,by rw [mem_sphere_zero_iff_norm,norm_line]; simp⟩

private lemma skin_one (z : Skin 1) : z = rightEnd ∨ z = leftEnd := by
  have h := mem_sphere_zero_iff_norm.mp z.property
  rw [norm_line] at h
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with e | e
  · left
    exact Subtype.ext (funext fun i => (congrArg z.val (Subsingleton.elim i 0)).trans e)
  · right
    exact Subtype.ext (funext fun i => (congrArg z.val (Subsingleton.elim i 0)).trans e)

private def cellParameter : C(Cell 1,I) :=
  ⟨fun z => ⟨(z.val 0 + 1)/2,by
    have e := mem_closedBall_zero_iff.mp z.property
    rw [norm_line,abs_le] at e
    constructor <;> linarith [e.1,e.2]⟩,by
    apply Continuous.subtype_mk
    exact (((continuous_apply 0).comp continuous_subtype_val).add continuous_const).div_const _⟩

lemma zero_sphere_extension {Y : Type} [TopologicalSpace Y] {y : Y}
    (h : Subsingleton (π_ 0 Y y)) (f : C(Skin 1,Y)) :
    ∃ g : C(Cell 1,Y), ∀ z, g (inc 1 z) = f z := by
  let := Extension.path_of_zero h
  let p := PathConnectedSpace.somePath (f leftEnd) (f rightEnd)
  refine ⟨p.toContinuousMap.comp cellParameter,fun z => ?_⟩
  change p (cellParameter (inc 1 z)) = f z
  rcases skin_one z with rfl | rfl
  · have e : cellParameter (inc 1 rightEnd) = 1 := by
      apply Subtype.ext
      change ((1 : ℝ) + 1)/2 = 1
      norm_num
    rw [e,p.target]
  · have e : cellParameter (inc 1 leftEnd) = 0 := by
      apply Subtype.ext
      change ((-1 : ℝ) + 1)/2 = 0
      norm_num
    rw [e,p.source]

end HaefligerThurston.Cells
