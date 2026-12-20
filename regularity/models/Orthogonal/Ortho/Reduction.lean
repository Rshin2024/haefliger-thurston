import Ortho.BarLiteral
import Uniform.Compare
import PlainCompareRealize
import Audit.Normal

/-!
# Orthogonal normal classifier at every positive differentiability order

The linear bar has no regularity parameter. Its comparison homeomorphism
keeps the weights, while the orthogonal reduction depends on them.
-/

noncomputable section
namespace RegularityProfile.Ortho
open HaefligerThurston
open scoped Topology unitInterval

/-- The fat one-object bar of the full orthogonal matrix group. -/
abbrev BO (n : ℕ) :=
  (Geometric.bar ↥(_root_.Matrix.orthogonalGroup (Fin n) ℝ)).Space

def pole (n : ℕ) : BO n := Geometric.OrthoReduction.matrixPole n

theorem matrix_topology (n : ℕ) :
    IsTopologicalGroup ↥(_root_.Matrix.orthogonalGroup (Fin n) ℝ) :=
  Geometric.OrthoReduction.matrix_topology n

def linearModel (n : ℕ) : BGL n ≃ₜ Geometric.BGL n :=
  (smoothLinear n).trans (PlainHaefliger.linearHomeo n)

lemma linear_vertex (n : ℕ) : linearModel n (vertex n) = Geometric.vertex n := rfl

def inclusion (n : ℕ) : C(BO n,BGL n) :=
  ⟨fun y => (linearModel n).symm (Geometric.OrthoReduction.includeMatrices n y),
    (linearModel n).symm.continuous.comp
      (Geometric.OrthoReduction.includeMatrices n).continuous⟩

def reduction (n : ℕ) : C(BGL n,BO n) :=
  ⟨fun x => Geometric.OrthoReduction.reduceMatrices n (linearModel n x),
    (Geometric.OrthoReduction.reduceMatrices n).continuous.comp (linearModel n).continuous⟩

variable {n : ℕ}

lemma inclusion_pole (n : ℕ) : inclusion n (pole n) = vertex n := by
  apply (linearModel n).injective
  rw [inclusion, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply, linear_vertex]
  rw [pole, ← Geometric.OrthoReduction.barMatrix_pole, Geometric.OrthoReduction.includeMatrices,
      ContinuousMap.coe_mk, Homeomorph.symm_apply_apply]
  exact Geometric.OrthoReduction.inclusion_pole n

theorem retraction (z : BO n) : reduction n (inclusion n z) = z := by
  change Geometric.OrthoReduction.reduceMatrices n
    (linearModel n ((linearModel n).symm (Geometric.OrthoReduction.includeMatrices n z))) = z
  rw [Homeomorph.apply_symm_apply]
  exact Geometric.OrthoReduction.matrices_retract z

lemma reduction_vertex (n : ℕ) : reduction n (vertex n) = pole n := by
  rw [← inclusion_pole, retraction]

theorem embedding (n : ℕ) : Topology.IsEmbedding (inclusion n) :=
  Topology.IsEmbedding.of_leftInverse retraction (reduction n).continuous (inclusion n).continuous

def motion (n : ℕ) : C(BGL n,C(I,BGL n)) :=
  ContinuousMap.curry ⟨fun z : BGL n × I =>
    (linearModel n).symm (Geometric.OrthoReduction.motion n (linearModel n z.1) z.2),
    (linearModel n).symm.continuous.comp
      (((Geometric.OrthoReduction.motion n).continuous.comp
        ((linearModel n).continuous.comp continuous_fst)).eval continuous_snd)⟩

lemma motion_apply (x : BGL n) (s : I) :
    motion n x s = (linearModel n).symm
      (Geometric.OrthoReduction.motion n (linearModel n x) s) := rfl

lemma motion_zero (x : BGL n) : motion n x 0 = x := by
  rw [motion_apply, Geometric.OrthoReduction.motion_zero, Homeomorph.symm_apply_apply]

lemma motion_one (x : BGL n) : motion n x 1 = inclusion n (reduction n x) := by
  rw [motion_apply, Geometric.OrthoReduction.matrices_end]
  rfl

lemma motion_fixed (z : BO n) (s : I) : motion n (inclusion n z) s = inclusion n z := by
  rw [motion_apply]
  have e : linearModel n (inclusion n z) =
      Geometric.OrthoReduction.includeMatrices n z := (linearModel n).apply_symm_apply _
  rw [e, Geometric.OrthoReduction.matrices_fix]
  rfl

lemma motion_vertex (n : ℕ) (s : I) : motion n (vertex n) s = vertex n := by
  rw [← inclusion_pole, motion_fixed]

def retractHomotopy (n : ℕ) : (ContinuousMap.id (BGL n)).HomotopyRel
    ((inclusion n).comp (reduction n)) (Set.range (inclusion n)) where
  toFun p := motion n p.2 p.1
  continuous_toFun := ((motion n).continuous.comp continuous_snd).eval continuous_fst
  map_zero_left := motion_zero
  map_one_left := motion_one
  prop' := by rintro s _ ⟨z,rfl⟩; exact motion_fixed z s

def barEquiv (n : ℕ) : ContinuousMap.HomotopyEquiv (BGL n) (BO n) where
  toFun := reduction n
  invFun := inclusion n
  left_inv := ⟨(retractHomotopy n).toHomotopy.symm⟩
  right_inv := by
    have e : (reduction n).comp (inclusion n) = ContinuousMap.id _ :=
      ContinuousMap.ext retraction
    rw [e]

variable [Regularity]

def normalBundle (n : ℕ) : C(BGamma n,BGL n) := ⟨normal n,Audit.normal_continuous n⟩

def seed (n : ℕ) : BGamma n := (basepoint n).val.1

theorem normal_seed (n : ℕ) : normalBundle n (seed n) = vertex n :=
  (basepoint n).property.1.symm

end RegularityProfile.Ortho
