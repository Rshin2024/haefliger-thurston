import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tensor pullback in the ordered Euclidean derivative norm

The one-slot hypothesis is a scalar Euclidean operator bound for the
transpose of the transport derivative. Iterating it costs exactly its
r-th power, independently of the number of tensor entries.
-/

noncomputable section
namespace HaefligerThurston.Factor

variable {J K : Type*} [Fintype J] [Fintype K]

abbrev Tensor (J : Type*) (r : ℕ) := (Fin r → J) → ℝ

def pull (A : J → J → ℝ) : (r : ℕ) → Tensor J r → Tensor J r
  | 0, v => v
  | r+1, v => fun k => ∑ j, A (k 0) j *
      pull A r (fun t => v (Fin.cons (α := fun _ => J) j t)) (Fin.tail k)

def MatrixBound (A : J → J → ℝ) (B : ℝ) :=
  ∀ v : J → ℝ, (∑ i, (∑ j, A i j * v j)^2) ≤ B^2 * ∑ i, v i ^ 2

lemma split_index {r : ℕ} (f : (Fin (r+1) → J) → ℝ) :
    (∑ k, f k) = ∑ i : J, ∑ t : Fin r → J, f (Fin.cons (α := fun _ => J) i t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (r+1) => J)).sum_comp f, Fintype.sum_prod_type]
  rfl

theorem pull_sq {A : J → J → ℝ} {B : ℝ} (hA : MatrixBound A B)
    (r : ℕ) (v : Tensor J r) :
    (∑ k, (pull A r v k)^2) ≤ (B^r)^2 * ∑ k, v k ^ 2 := by
  induction r with
  | zero => simp [pull]
  | succ r ih =>
    let u := fun j (t : Fin r → J) => v (Fin.cons (α := fun _ => J) j t)
    rw [split_index, split_index (fun k => v k ^ 2)]
    simp only [pull, Fin.cons_zero, Fin.tail_cons]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ t : Fin r → J, B^2 * ∑ j, (pull A r (u j) t)^2 :=
        Finset.sum_le_sum (fun t _ => hA (fun j => pull A r (u j) t))
      _ = B^2 * ∑ j, ∑ t, (pull A r (u j) t)^2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ B^2 * ∑ j, (B^r)^2 * ∑ t, u j t ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ih (u j)) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, pow_succ B r, mul_pow]; unfold u; ring

/-- Vector-valued version. The outer index represents output components. -/
theorem vector_pull_sq {A : J → J → ℝ} {B : ℝ} (hA : MatrixBound A B)
    (r : ℕ) (v : K → Tensor J r) :
    (∑ i, ∑ k, (pull A r (v i) k)^2) ≤ (B^r)^2 * ∑ i, ∑ k, v i k ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => pull_sq hA r (v i)

/-- Euclidean norm version after an additional matrix acts on the output
index. The matrix can be the cutoff multiplied by the identity plus an error. -/
theorem tensor_bound {A : J → J → ℝ} {B : ℝ} (hA : MatrixBound A B) (hb : 0 ≤ B)
    {M : K → K → ℝ} {w : ℝ} (hM : MatrixBound M w) (hw : 0 ≤ w)
    (r : ℕ) (v : K → Tensor J r) :
    Real.sqrt (∑ i, ∑ k, (∑ j, M i j * pull A r (v j) k)^2) ≤
      w * B^r * Real.sqrt (∑ i, ∑ k, v i k ^ 2) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_assoc, Finset.sum_comm]
  calc
    _ ≤ ∑ k, w^2 * ∑ j, (pull A r (v j) k)^2 :=
      Finset.sum_le_sum fun k _ => hM (fun j => pull A r (v j) k)
    _ = w^2 * ∑ j, ∑ k, (pull A r (v j) k)^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (vector_pull_sq hA r v) (sq_nonneg _)

end HaefligerThurston.Factor
