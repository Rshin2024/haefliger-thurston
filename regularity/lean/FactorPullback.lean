import FactorEuclidean
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Exact norm bound for pulling back a Euclidean derivative tensor

Taking the adjoint proves the one-slot matrix inequality. The recursive
array operation is identified with evaluation on the transformed basis,
so the r-fold operator bound applies to actual multilinear derivatives.
-/

noncomputable section
namespace HaefligerThurston.Factor.Coordinates
open scoped RealInnerProductSpace ContDiff
variable {I : Type*} [Fintype I] [DecidableEq I]

def matrix (A : Space I →L[ℝ] Space I) (i j : I) := A (axis I i) j

omit [DecidableEq I] in
lemma norm_sq (x : Space I) : ‖x‖^2 = ∑ i, x i ^ 2 := by
  simpa only [Real.norm_eq_abs,sq_abs] using EuclideanSpace.norm_sq_eq x

lemma matrix_bound (A : Space I →L[ℝ] Space I) : MatrixBound (matrix A) ‖A‖ := by
  intro v
  let x : Space I := WithLp.toLp 2 v
  have he (i : I) : ∑ j, matrix A i j * v j = A.adjoint x i := by
    have ha := A.adjoint_inner_right (axis I i) x
    rw [axis, EuclideanSpace.inner_single_left] at ha
    simp only [map_one,one_mul] at ha
    rw [ha, EuclideanSpace.inner_eq_star_dotProduct]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro j _
    simp [x,matrix,axis,mul_comm]
  simp_rw [he]
  change (∑ i, A.adjoint x i ^ 2) ≤ ‖A‖^2 * ∑ i, x i ^ 2
  rw [← norm_sq,← norm_sq,← mul_pow]
  have hh := A.adjoint.le_opNorm x
  rw [ContinuousLinearMap.adjoint.norm_map] at hh
  exact pow_le_pow_left₀ (norm_nonneg _) hh 2

lemma axis_sum (x : Space I) : ∑ i, x i • axis I i = x := by
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, axis]
    using (EuclideanSpace.basisFun I ℝ).sum_repr x

def axes {r : ℕ} (u : Fin r → I) := fun j => axis I (u j)

omit [Fintype I] in
lemma axes_cons {r : ℕ} (i : I) (u : Fin r → I) :
    axes (Fin.cons (α := fun _ => I) i u) =
      Fin.cons (α := fun _ => Space I) (axis I i) (axes u) := by
  funext j
  cases j using Fin.cases <;> simp [axes]

lemma scalar_pull (A : Space I →L[ℝ] Space I) (r : ℕ)
    (B : Space I [×r]→L[ℝ] Space I) (j : I) (u : Fin r → I) :
    pull (matrix A) r (fun t => B (axes t) j) u =
      B (fun i => A (axis I (u i))) j := by
  induction r with
  | zero =>
    have he : axes u = fun i => A (axis I (u i)) := Subsingleton.elim _ _
    rw [pull,he]
  | succ r ih =>
    let w := fun i => A (axis I (u i))
    let v := Fin.tail w
    let out : Space I →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) j
    let L : Space I →L[ℝ] ℝ := out.comp
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Space I) (Space I) v).comp B.curryLeft)
    have he : L (w 0) = B w j := by
      change B.curryLeft (w 0) (Fin.tail w) j = _
      rw [ContinuousMultilinearMap.curryLeft_apply, Fin.cons_self_tail]
    change _ = B w j
    rw [← he,← axis_sum (w 0),map_sum,pull]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul]
    have hih := ih (B.curryLeft (axis I i)) (Fin.tail u)
    simp_rw [axes_cons, ← ContinuousMultilinearMap.curryLeft_apply]
    rw [hih]
    rfl

lemma array_norm_sq {r : ℕ} (B : Space I [×r]→L[ℝ] Space I) (A : Space I →L[ℝ] Space I) :
    (∑ u : Fin r → I, ‖B (fun i => A (axis I (u i)))‖^2) ≤
      (‖A‖^r)^2 * ∑ u : Fin r → I, ‖B (axes u)‖^2 := by
  have he := vector_pull_sq (matrix_bound A) r (fun j t => B (axes t) j)
  simp_rw [scalar_pull] at he
  simp_rw [norm_sq]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun (u : Fin r → I) (j : I) => (B (axes u) j)^2)]
  exact he

def evalArray {r : ℕ} (B : Space I [×r]→L[ℝ] Space I) (A : Space I →L[ℝ] Space I) :
    Level I r := WithLp.toLp 2 (fun u => B (fun i => A (axis I (u i))))

lemma evalArray_bound {r : ℕ} (B : Space I [×r]→L[ℝ] Space I) (A : Space I →L[ℝ] Space I) :
    ‖evalArray B A‖ ≤ ‖A‖^r * ‖evalArray B (ContinuousLinearMap.id ℝ _)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
  exact array_norm_sq B A

end HaefligerThurston.Factor.Coordinates
