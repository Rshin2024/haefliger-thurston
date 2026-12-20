import Ortho.BarMatrix

/-!
# The literal one-object bar of mathlib's orthogonal matrix group

A continuous multiplicative equivalence commutes with every face,
so it gives a homeomorphism on fat bar spaces.
-/
noncomputable section
namespace HaefligerThurston.Geometric.OrthoReduction
open scoped Topology unitInterval

section
variable {A B : Type} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]

def barMap (e : A ≃* B) (h : Continuous e) : Diagram.Transform (bar A) (bar B) where
  app k := ⟨fun p => ⟨fun i j => e (p.val i j),
    fun i => (congrArg e (p.property.identity i)).trans (map_one e),
    fun i j l => (congrArg e (p.property.product i j l)).trans (map_mul e _ _)⟩,by
      apply Continuous.subtype_mk
      exact continuous_pi fun i => continuous_pi fun j =>
        h.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))⟩
  respects _ _ _ := rfl

lemma bar_left (e : A ≃* B) (h : Continuous e) (g : Continuous e.symm)
    (x : (bar A).Space) :
    (barMap e.symm g).realize ((barMap e h).realize x) = x := by
  induction x using Quot.ind with
  | mk p =>
    exact congrArg ((bar A).cell p.2.1)
      (Subtype.ext (funext fun i => funext fun j => e.symm_apply_apply (p.2.2.val i j)))

def barHomeo (e : A ≃* B) (h : Continuous e) (g : Continuous e.symm) :
    (bar A).Space ≃ₜ (bar B).Space where
  toFun := (barMap e h).realize
  invFun := (barMap e.symm g).realize
  left_inv := bar_left e h g
  right_inv := bar_left e.symm g h
  continuous_toFun := (barMap e h).realize.continuous
  continuous_invFun := (barMap e.symm g).realize.continuous

end

abbrev MatrixBO (n : ℕ) := (bar (OMatrix n)).Space
def matrixPole (n : ℕ) : MatrixBO n := (bar (OMatrix n)).point (neutral _ 0)

def barMatrix (n : ℕ) : BO n ≃ₜ MatrixBO n :=
  barHomeo (matrixIso n) (matrix_continuous n) (matrix_symm_continuous n)

lemma barMatrix_pole (n : ℕ) : barMatrix n (pole n) = matrixPole n :=
  congrArg (bar (OMatrix n)).point
    (Subtype.ext (funext fun _ => funext fun _ => map_one (matrixIso n)))

def barEquivalence (n : ℕ) : ContinuousMap.HomotopyEquiv (BGL n) (MatrixBO n) :=
  (equivalence n).trans (barMatrix n).toHomotopyEquiv

def includeMatrices (n : ℕ) : C(MatrixBO n,BGL n) :=
  ⟨fun y => inclusion n ((barMatrix n).symm y),
    (inclusion n).continuous.comp (barMatrix n).symm.continuous⟩

def reduceMatrices (n : ℕ) : C(BGL n,MatrixBO n) :=
  ⟨fun x => barMatrix n (reduction n x),
    (barMatrix n).continuous.comp (reduction n).continuous⟩

lemma matrices_retract {n : ℕ} (y : MatrixBO n) :
    reduceMatrices n (includeMatrices n y) = y :=
  (congrArg (barMatrix n) (retraction ((barMatrix n).symm y))).trans
    ((barMatrix n).apply_symm_apply y)

lemma matrices_fix {n : ℕ} (y : MatrixBO n) (s : I) :
    motion n (includeMatrices n y) s = includeMatrices n y :=
  motion_fixed _ _

lemma matrices_end {n : ℕ} (x : BGL n) :
    motion n x 1 = includeMatrices n (reduceMatrices n x) :=
  (motion_one x).trans
    (congrArg (inclusion n) ((barMatrix n).symm_apply_apply (reduction n x)).symm)

def matrixRetraction (n : ℕ) : (ContinuousMap.id (BGL n)).HomotopyRel
    ((includeMatrices n).comp (reduceMatrices n)) (Set.range (includeMatrices n)) where
  toFun p := motion n p.2 p.1
  continuous_toFun := ((motion n).continuous.comp continuous_snd).eval continuous_fst
  map_zero_left := motion_zero
  map_one_left := matrices_end
  prop' := by rintro s _ ⟨z,rfl⟩; exact matrices_fix z s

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

end HaefligerThurston.Geometric.OrthoReduction
