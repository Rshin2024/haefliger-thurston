import OrthoBarMatrix
import OrthoBar

/-!
# The literal one-object bar of mathlib's orthogonal matrix group

A continuous multiplicative equivalence commutes with every face,
so it gives a homeomorphism on fat bar spaces.
-/
noncomputable section
namespace HaefligerThurston.Geometric.OrthoBar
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

def matrixClassifier (n : ℕ) : C(BGamma n,MatrixBO n) :=
  ⟨fun x => barMatrix n (classifier n x),(barMatrix n).continuous.comp (classifier n).continuous⟩

abbrev MatrixFiber (n : ℕ) := HomotopyFiber (matrixClassifier n) (matrixPole n)

def matrixPoint (n : ℕ) : MatrixFiber n :=
  ⟨(origin n,ContinuousMap.const _ (matrixPole n)),
    ((congrArg (barMatrix n) (classifier_origin n)).trans (barMatrix_pole n)).symm,rfl⟩

def matrixFiberHomeo (n : ℕ) : OrthogonalFiber n ≃ₜ MatrixFiber n := by
  refine ((Homeomorph.refl (BGamma n)).prodCongr
    ((Homeomorph.refl I).arrowCongr (barMatrix n))).subtype ?_
  intro z
  change z.2 0 = classifier n z.1 ∧ z.2 1 = pole n ↔
    barMatrix n (z.2 0) = barMatrix n (classifier n z.1) ∧ barMatrix n (z.2 1) = matrixPole n
  rw [← barMatrix_pole,(barMatrix n).injective.eq_iff,(barMatrix n).injective.eq_iff]

lemma matrixFiber_point (n : ℕ) :
    matrixFiberHomeo n (orthogonalPoint n) = matrixPoint n :=
  Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => barMatrix_pole n))

def matrixFiberEquiv (n : ℕ) : ContinuousMap.HomotopyEquiv (Framed n) (MatrixFiber n) :=
  (fiberEquiv n).trans (matrixFiberHomeo n).toHomotopyEquiv

end HaefligerThurston.Geometric.OrthoBar
