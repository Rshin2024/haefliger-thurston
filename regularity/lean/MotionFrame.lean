import MotionOrientation

/-! A uniformly bounded, oriented family of charts for arbitrary
unit normals. An arbitrary linear identification calibrates orientation. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}

open Smooth Fourier Fourier.Slot
open Module
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    [FiniteDimensional ℝ F]

variable {o : ι} {q : Charts I (Space ι) F}

abbrev Across (o : ι) := Boxes.Free ({o} : Set ι)

def extend (o : ι) (L : Across o ≃L[ℝ] F) : Space ι ≃L[ℝ] ℝ × F :=
  (Boxes.decompose o).trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr L)

omit [FiniteDimensional ℝ F] in
lemma from_axis (L : Across o ≃L[ℝ] F) : extend o L (Boxes.target o).vector = (1,0) := by
  have a : Boxes.decompose o (Boxes.target o).vector = (1,0) := by
    apply Prod.ext
    · change (EuclideanSpace.single o (1:ℝ)) o = 1
      simp
    · funext i
      change (EuclideanSpace.single o (1:ℝ)) i.val = 0
      simp [show i.val ≠ o from i.property]
  rw [extend,ContinuousLinearEquiv.trans_apply,a]
  exact Prod.ext rfl (map_zero L)

omit [FiniteDimensional ℝ F] in
lemma along (L : Across o ≃L[ℝ] F) (z : Space ι) :
    (extend o L z).1 = ⟪(Boxes.target o).vector,z⟫ := by
  change z o = ⟪EuclideanSpace.single o (1:ℝ),z⟫
  simp [EuclideanSpace.inner_single_left]

lemma perpendicular (o : ι) (e : Space ι ≃L[ℝ] ℝ × F) :
    Nonempty (Across o ≃L[ℝ] F) := by
  have h := e.toLinearEquiv.finrank_eq.symm.trans (Boxes.decompose o).toLinearEquiv.finrank_eq
  rw [Module.finrank_prod,Module.finrank_prod] at h
  exact ⟨ContinuousLinearEquiv.ofFinrankEq (Nat.add_left_cancel h.symm)⟩

def Positive (q : Charts I (Space ι) F) (e : Space ι ≃L[ℝ] ℝ × F) :=
  ∀ i, 0 < det ((q.frame i).trans e.symm)

structure Aligned (q : Charts I (Space ι) F) (U : I → Axis ι) : Prop where
  axis : ∀ i, q.axis i 1 = (U i).vector ∨ q.axis i 1 = -(U i).vector
  normal : ∀ i x, q.normal i x = ⟪q.axis i 1,x⟫

end HaefligerThurston.Motion
