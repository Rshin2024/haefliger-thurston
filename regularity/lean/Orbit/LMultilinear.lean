import Orbit.Profile

/-!
# Coordinate pullback of an arbitrary multilinear form

The index sum ranges over all functions from argument slots to coordinate
indices. Each column of the derivative is expanded independently, so no
symmetry assumption on the multilinear form is required.
-/

noncomputable section
namespace HTOrbit

variable {d : Shape}

private theorem coord_sum (v : E d) : ∑ i : I d, v i • basis i = v := by
  simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr,basis]
    using (EuclideanSpace.basisFun (I d) ℝ).sum_repr v

theorem pull_multilinear (A : Matrix d) (T : (E d) [×d.d]→L[ℝ] ℝ) (i : Ind d) :
    pull A (fun j : Ind d => T (fun l => basis (j l))) i =
      T (fun l => A (basis (i l))) := by
  let v (l : Fin d.d) := A (basis (i l))
  calc
    _ = ∑ j : Ind d, T.toMultilinearMap (fun l => (v l) (j l) • basis (j l)) := by
      unfold pull
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MultilinearMap.map_smul_univ,smul_eq_mul]
      rfl
    _ = T.toMultilinearMap (fun l => ∑ j : I d, (v l) j • basis j) :=
      (T.toMultilinearMap.map_sum (α:=fun _ => I d)
        (fun l j => (v l) j • basis j)).symm
    _ = _ := by simp only [coord_sum]; rfl

theorem pull_form (A : Matrix d) (g : D d) (x : E d) (i : Ind d) :
    pull A (form g x) i =
      iteratedFDeriv ℝ d.d (fun y => Real.log |jac g y|) x (fun l => A (basis (i l))) :=
  pull_multilinear A _ i

end HTOrbit
