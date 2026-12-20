import FiniteCritical.HurFaces
import FiniteDirect.AffinePlotOrderedPrism

/-!
The singular prism identity with values in any abelian group.
Use the ordered prism of marked vertices before passing to any quotient.
Each marked simplex is read by its affine time and spatial projections.
-/

noncomputable section
namespace HTFamily.M

open FiniteOrderTools FiniteOrderTools.Hur
open FiniteOrderTools.AffinePlot FiniteOrderTools.AffinePlot.Prism
open FiniteOrderTools.AffinePlot.Stairs FiniteOrderTools.Refinement.Tuples
open scoped unitInterval

namespace PrismEval
variable {k n m : ℕ} {Y A : Type} [TopologicalSpace Y] [AddCommGroup A]

private lemma cut (i : Fin (n+2)) (t : S n) :
    bary (facePoints i) t = Hur.insert i t := by
  apply Subtype.ext
  funext j
  erw [bary_at]
  change _ = FunOnFinite.linearMap ℝ ℝ i.succAbove t.val j
  rw [FunOnFinite.linearMap_apply_apply]
  simp [facePoints, Pi.single_apply, Finset.sum_filter, eq_comm]

private def cell (v : Fin (m+1) → Mark n) : C(S m, I × S n) :=
  ⟨fun x => (⟨time v x, time_mem v x⟩, point v x), by
    exact (((stamp v).continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      (((interpolate (base v)).continuous.comp continuous_subtype_val).subtype_mk _)⟩

private lemma cell_face (D : C(I × S n,Y)) (v : Fin (m+2) → Mark n) (i : Fin (m+2)) :
    face i (D.comp (cell v)) = D.comp (cell (fun j => v (i.succAbove j))) := by
  apply ContinuousMap.ext
  intro t
  change D (cell v (Hur.insert i t)) = D (cell _ t)
  apply congrArg D
  exact Prod.ext
    (Subtype.ext ((congrArg (time v) (cut i t).symm).trans (time_face v i t)))
    ((congrArg (point v) (cut i t).symm).trans (point_face v i t))

private lemma cell_side (D : C(I × S (n+1),Y)) (i : Fin (n+2)) (v : Fin (m+1) → Mark n) :
    D.comp (cell (liftFace i ∘ v)) =
      (D.comp ((ContinuousMap.id I).prodMap (Hur.insert i))).comp (cell v) := by
  apply ContinuousMap.ext
  intro t
  change D (cell _ t) = D ((cell v t).1, Hur.insert i (cell v t).2)
  apply congrArg D
  exact Prod.ext (Subtype.ext (lifted_time v i t))
    ((lifted_point v i t).trans (cut i (point v t)))

private lemma cell_high :
    cell (high : Fin (n+1) → Mark n) =
      (ContinuousMap.const _ (1:I)).prodMk (ContinuousMap.id _) := by
  apply ContinuousMap.ext
  intro t
  exact Prod.ext (Subtype.ext (time_high t)) (point_high t)

private lemma cell_low :
    cell (low : Fin (n+1) → Mark n) =
      (ContinuousMap.const _ (0:I)).prodMk (ContinuousMap.id _) := by
  apply ContinuousMap.ext
  intro t
  exact Prod.ext (Subtype.ext (time_low t)) (point_low t)

private def evaluate (w : C(S (k+1),Y) → A) (D : C(I × S n,Y)) : Raw (Mark n) →+ A :=
  render (fun v : Fin (k+2) → Mark n => w (D.comp (cell v)))

private lemma evaluate_boundary (w : C(S (k+1),Y) → A)
    (hw : ∀ g : C(S (k+2),Y), ∑ i : Fin (k+3), (-1 : ℤ)^i.val • w (face i g) = 0)
    (D : C(I × S n,Y)) (z : Raw (Mark n)) :
    evaluate w D (boundary _ z) = 0 := by
  have h := render_boundary (fun _ : Fin (k+3) → Mark n => (0 : A))
    (fun v : Fin (k+2) → Mark n => w (D.comp (cell v))) (0 : A →+ A)
    (by
      intro v
      symm
      simpa only [cell_face, map_zero] using hw (D.comp (cell v))) z
  exact h.symm

private lemma evaluate_side (w : C(S (k+1),Y) → A) (D : C(I × S (n+1),Y))
    (i : Fin (n+2)) (z : Raw (Mark n)) :
    evaluate w D (reindex (liftFace i) z) =
      evaluate w (D.comp ((ContinuousMap.id I).prodMap (Hur.insert i))) z := by
  rw [evaluate, evaluate, render_map]
  simp only [cell_side]

end PrismEval

open PrismEval

theorem prism_formula {k : ℕ} {Y A : Type} [TopologicalSpace Y] [AddCommGroup A]
    (w : C(S (k+1),Y) → A)
    (hw : ∀ g : C(S (k+2),Y), ∑ i : Fin (k+3), (-1 : ℤ)^i.val • w (face i g) = 0) :
    ∃ t : C(I × S k,Y) → A, ∀ D : C(I × S (k+1),Y),
      w (D.comp ((ContinuousMap.const _ (1:I)).prodMk (ContinuousMap.id _))) =
      w (D.comp ((ContinuousMap.const _ (0:I)).prodMk (ContinuousMap.id _))) +
      ∑ i : Fin (k+2), (-1 : ℤ)^i.val • t (D.comp ((ContinuousMap.id I).prodMap (Hur.insert i))) := by
  refine ⟨fun E => evaluate w E (slab k), ?_⟩
  intro D
  have h := congrArg (evaluate w D) (slab_boundary k)
  rw [map_add, evaluate_boundary w hw, zero_add, map_sub] at h
  simp only [map_sum, map_zsmul, evaluate_side] at h
  unfold evaluate at h ⊢
  rw [render_vector, render_vector, cell_high, cell_low] at h
  rw [← sub_eq_iff_eq_add', h]

end HTFamily.M
