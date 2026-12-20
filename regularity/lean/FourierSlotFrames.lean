import FourierSlotCoordinates
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
/-!
# Uniform coordinates for arbitrary permitted compression directions
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

open Graph Graph.Color
variable {N : ℕ} {M : Localize.Markers ι N} {R : Set ι} {a : ι→ℝ} {z : Space ι}

namespace Boxes

variable {i : ι} {c : Code M R}
open ThinArray.Slit


variable [DecidableEq ι]

def decompose (i : ι) : Space ι ≃L[ℝ] ℝ × Free ({i}:Set ι) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun z := (z i,fun j => z j.val)
    invFun x := WithLp.toLp 2 (fun j => if h : j=i then x.1 else x.2 ⟨j,h⟩)
    left_inv z := by
      ext j
      dsimp only
      split
      · subst j;rfl
      · rfl
    right_inv x := by
      refine Prod.ext ?_ ?_
      · simp
      funext j
      have h : j.val≠i := j.property
      simp [h]
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def target (i : ι) : Axis ι :=
  ⟨EuclideanSpace.single i 1,by simp⟩

def turn (u : Axis ι) (i : ι) :=
  Submodule.reflection (ℝ ∙ (u.vector-(target i).vector))ᗮ

lemma sends (u : Axis ι) (i : ι) : turn u i u.vector=(target i).vector :=
  Submodule.reflection_sub (u.unit.trans (target i).unit.symm)

lemma coordinate (u : Axis ι) (i : ι) (z : Space ι) :
    (turn u i z) i=⟪u.vector,z⟫ := by
  have h := (turn u i).inner_map_map u.vector z
  rw [sends,target] at h
  simpa [EuclideanSpace.inner_single_left] using h

def probe (R : Set ι) (u : Axis ι) (i : ι) :=
  ((split R).symm.trans (turn u i).toContinuousLinearEquiv).trans (decompose i)

lemma probe_first (u : Axis ι) (i : ι) (z : Room R) :
    (probe R u i z).1=⟪u.vector,(split R).symm z⟫ :=
  coordinate _ _ _

lemma probe_forward (u : Axis ι) (i : ι) :
    ‖(probe R u i).toContinuousLinearMap‖ ≤
      ‖(decompose i).toContinuousLinearMap‖*‖(split R).symm.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [mul_assoc]
  have h := (decompose i).toContinuousLinearMap.le_opNorm (turn u i ((split R).symm z))
  rw [(turn u i).norm_map] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((split R).symm.toContinuousLinearMap.le_opNorm _)
    (norm_nonneg _))

lemma probe_backward (u : Axis ι) (i : ι) :
    ‖(probe R u i).symm.toContinuousLinearMap‖ ≤
      ‖(split R).toContinuousLinearMap‖*‖(decompose i).symm.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [mul_assoc]
  have h := (split R).toContinuousLinearMap.le_opNorm ((turn u i).symm ((decompose i).symm z))
  rw [(turn u i).symm.norm_map] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((decompose i).symm.toContinuousLinearMap.le_opNorm _)
    (norm_nonneg _))

structure Direction (I : Type) (R : Set ι) where
  axis : I→Axis ι
  fixed : ∀ i, ∀ j∈R, (axis i).vector j=0

def views {I : Type} (i : ι) (u : Direction I R) :
    Coordinates I (Room R) (ℝ × Free ({i}:Set ι)) where
  e t := probe R (u.axis t) i
  C := ‖(decompose i).toContinuousLinearMap‖*‖(split R).symm.toContinuousLinearMap‖+
       ‖(split R).toContinuousLinearMap‖*‖(decompose i).symm.toContinuousLinearMap‖+1
  positive := by positivity
  forward t := (probe_forward _ _).trans
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right zero_le_one))
  backward t := (probe_backward _ _).trans
    ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right zero_le_one))

end Boxes

end HaefligerThurston.Fourier.Slot
