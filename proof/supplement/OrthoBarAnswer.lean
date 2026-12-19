import OrthoBarAll
import DirectAnswer

/-!
# Connectivity in the matrix BO convention

This optional application imports the direct proof. The reduction,
homotopy equivalences, and comparison of statements in OrthoBarAll
have no dependence on that proof.
-/
noncomputable section
namespace HaefligerThurston.Geometric.OrthoBar
open scoped Topology

/-- The entrywise topology on the orthogonal matrices is a group topology. -/
theorem matrix_topology (n : ℕ) : IsTopologicalGroup (OMatrix n) where
  continuous_mul := by
    apply (matrixHomeo n).symm.isEmbedding.continuous_iff.mpr
    exact (((matrix_symm_continuous n).comp continuous_fst).mul
      ((matrix_symm_continuous n).comp continuous_snd)).congr
        (fun p => (map_mul (matrixIso n).symm p.1 p.2).symm)
  continuous_inv := by
    apply (matrixHomeo n).symm.isEmbedding.continuous_iff.mpr
    exact (matrix_symm_continuous n).inv.congr
      (fun p => (map_inv (matrixIso n).symm p).symm)

theorem answer : MatrixQuestion := matrix_iff.mpr HaefligerThurston.smooth

lemma transfer {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {r : ℕ}
    (e : ContinuousMap.HomotopyEquiv X Y) (h : Direct.UpTo X r) : Direct.UpTo Y r := by
  intro i hi f
  obtain ⟨x,hx⟩ := h i hi (e.invFun.comp f)
  exact ⟨e.toFun x,(e.right_inv.symm.comp (.refl f)).trans
    ((ContinuousMap.Homotopic.refl e.toFun).comp hx)⟩

theorem unbased (n : ℕ) (hn : 0 < n) : Direct.UpTo (MatrixFiber n) (2*n) :=
  transfer (matrixFiberEquiv n) (Direct.rim_null hn (HaefligerThurston.smooth n hn))

theorem all_points (n : ℕ) (hn : 0 < n) (x : MatrixFiber n) (i : ℕ) (hi : i ≤ 2*n) :
    Subsingleton (HomotopyGroup.Pi i (MatrixFiber n) x) :=
  (unbased n hn).all_points x i hi

theorem extend {n i : ℕ} (hn : 0 < n) (hi : i ≤ 2*n)
    (f : C(↥(Metric.sphere (0 : Model (i+1)) 1),MatrixFiber n)) :
    ∃ g : C(↥(Metric.closedBall (0 : Model (i+1)) 1),MatrixFiber n),
      ∀ z : ↥(Metric.sphere (0 : Model (i+1)) 1),
        g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z :=
  (unbased n hn).fills hi f

#print axioms matrix_topology
#print axioms answer
#print axioms all_points
#print axioms extend

end HaefligerThurston.Geometric.OrthoBar
