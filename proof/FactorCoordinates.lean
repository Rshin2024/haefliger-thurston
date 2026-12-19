import FactorSobolevGain
import Mathlib.Tactic.Module

/-!
# Concrete Euclidean derivative arrays

An order-k array is an ℓ² family of output vectors indexed by ordered
k-tuples of coordinate directions. Splitting off the first index gives
the continuous curry map and the exact ordered norm identity.
-/

noncomputable section
namespace HaefligerThurston.Factor.Coordinates

variable (I : Type*) [Fintype I] [DecidableEq I]

abbrev Space (I : Type*) := EuclideanSpace ℝ I
abbrev Level (I : Type*) (k : ℕ) := PiLp 2 (fun _ : Fin k → I => Space I)

def axis (i : I) : Space I := EuclideanSpace.single i 1

def slice (k : ℕ) (z : Level I (k+1)) (i : I) : Level I k :=
  WithLp.toLp 2 (fun t => z (Fin.cons (α := fun _ => I) i t))

def action (k : ℕ) (z : Level I (k+1)) : Space I →L[ℝ] Level I k :=
  LinearMap.toContinuousLinearMap {
    toFun x := ∑ i, x i • slice I k z i
    map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
    map_smul' a x := by simp [mul_smul, Finset.smul_sum]
  }

def curry (k : ℕ) : Level I (k+1) →L[ℝ] Space I →L[ℝ] Level I k :=
  LinearMap.toContinuousLinearMap {
    toFun z := action I k z
    map_add' z w := by
      apply ContinuousLinearMap.ext
      intro x
      change (∑ i, x i • slice I k (z+w) i) =
        (∑ i, x i • slice I k z i) + ∑ i, x i • slice I k w i
      have he (i : I) : slice I k (z+w) i = slice I k z i + slice I k w i := rfl
      simp only [he, smul_add, Finset.sum_add_distrib]
    map_smul' a z := by
      apply ContinuousLinearMap.ext
      intro x
      change (∑ i, x i • slice I k (a • z) i) = a • ∑ i, x i • slice I k z i
      have he (i : I) : slice I k (a • z) i = a • slice I k z i := rfl
      simp only [he, Finset.smul_sum, smul_comm a]
  }

def uncurry (k : ℕ) : (Space I →L[ℝ] Level I k) →L[ℝ] Level I (k+1) :=
  LinearMap.toContinuousLinearMap {
    toFun F := WithLp.toLp 2 (fun t => F (axis I (t 0)) (Fin.tail t))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

lemma curry_axis (k : ℕ) (z : Level I (k+1)) (i : I) :
    curry I k z (axis I i) = slice I k z i := by
  change (∑ j, axis I i j • slice I k z j) = _
  simp [axis, ite_smul]

lemma curry_uncurry (k : ℕ) (F : Space I →L[ℝ] Level I k) :
    curry I k (uncurry I k F) = F := by
  have he (i : I) : curry I k (uncurry I k F) (axis I i) = F (axis I i) := by
    rw [curry_axis]
    apply PiLp.ext
    intro t
    change F (axis I (Fin.cons (α := fun _ => I) i t 0)) (Fin.tail (Fin.cons (α := fun _ => I) i t)) = _
    rw [Fin.cons_zero, Fin.tail_cons]
  apply ContinuousLinearMap.ext
  intro x
  rw [← (EuclideanSpace.basisFun I ℝ).sum_repr x, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, EuclideanSpace.basisFun_apply]
  exact congrArg _ (he i)

lemma uncurry_curry (k : ℕ) (z : Level I (k+1)) :
    uncurry I k (curry I k z) = z := by
  apply PiLp.ext
  intro t
  change curry I k z (axis I (t 0)) (Fin.tail t) = _
  rw [curry_axis]
  change z (Fin.cons (t 0) (Fin.tail t)) = _
  rw [Fin.cons_self_tail]

theorem ordered : Jets.Ordered (curry I) (axis I) := by
  intro k z
  rw [PiLp.norm_sq_eq_of_L2 _ z, split_index (fun t => ‖z t‖^2)]
  simp_rw [curry_axis, PiLp.norm_sq_eq_of_L2 (fun _ : Fin k → I => Space I)]
  rfl

end HaefligerThurston.Factor.Coordinates
