import Pair.Profile

/-! # Evaluating tensor powers against coordinate arrays

The columns of the linear map are expanded independently in every slot.
The evaluation formula therefore applies to an arbitrary tensor.
-/

namespace HTPair.Local

variable {d : Shape}

lemma dot_power (u v : E d) :
    dot (power u) (power v) = (inner ℝ u v)^d.d := by
  have h : inner ℝ u v = ∑ i : I d, u i * v i := by
    simp [PiLp.inner_apply, mul_comm]
  rw [h, Fintype.sum_pow]
  simp only [dot, power, Finset.prod_mul_distrib]

private lemma apply_coord (A : Matrix d) (u : E d) (j : I d) :
    (A u) j = ∑ i : I d, u i * (A (basis i)) j := by
  have hu : (∑ i : I d, u i • basis i) = u := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, basis]
      using (EuclideanSpace.basisFun (I d) ℝ).sum_repr u
  let L := EuclideanSpace.proj (𝕜 := ℝ) j
  have h := congrArg (L.comp A) hu
  rw [map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  exact h.symm

lemma dot_pull (A : Matrix d) (u : E d) (V : Tensor d) :
    dot (power u) (pull A V) = dot (power (A u)) V := by
  unfold dot pull power
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [apply_coord A u]
  rw [Fintype.prod_sum (κ := fun _ : Fin d.d => I d)
    (fun l i => u i * (A (basis i)) (j l)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.prod_mul_distrib,mul_assoc]

#print axioms dot_power
#print axioms dot_pull

end HTPair.Local
