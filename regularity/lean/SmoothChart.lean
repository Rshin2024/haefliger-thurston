import SharpResult
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
open Metric Filter Topology
open scoped ContDiff
/-! The differential algebra of all actual smooth real functions on
Euclidean space, considered as an algebra over ℚ. -/
noncomputable section
namespace HaefligerThurston.Smooth

abbrev Space (ι : Type) := EuclideanSpace ℝ ι
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def algebra (ι : Type) [Fintype ι] : Subalgebra ℚ (Space ι → ℝ) where
  carrier := {v | ContDiff ℝ ∞ v}
  mul_mem' := by
    intro f g h k
    change ContDiff ℝ ∞ f at h
    change ContDiff ℝ ∞ g at k
    exact h.mul k
  add_mem' := by
    intro f g h k
    change ContDiff ℝ ∞ f at h
    change ContDiff ℝ ∞ g at k
    exact h.add k
  algebraMap_mem' q := by
    change ContDiff ℝ ∞ (fun _ : Space ι => algebraMap ℚ ℝ q)
    exact contDiff_const

abbrev Fun (ι : Type) [Fintype ι] := ↥(algebra ι)

omit [DecidableEq ι] in
lemma smooth (u : Fun ι) : ContDiff ℝ ∞ u.val := u.property

omit [DecidableEq ι] in
lemma diff (u : Fun ι) (x : Space ι) : DifferentiableAt ℝ u.val x :=
  (smooth u).differentiable (by simp) _

def unit (i : ι) : Space ι := EuclideanSpace.single i 1

def dx (i : ι) (u : Fun ι) : Fun ι :=
  ⟨fun x => (fderiv ℝ u.val x) (unit i),
    ((smooth u).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const⟩

def deriv (i : ι) : Derivation ℚ (Fun ι) (Fun ι) where
  toFun := dx i
  map_add' u v := by
    apply Subtype.ext; funext x
    change fderiv ℝ (u.val+v.val) x (unit i) =
      fderiv ℝ u.val x (unit i) + fderiv ℝ v.val x (unit i)
    rw [fderiv_add (diff u x) (diff v x)]
    rfl
  map_smul' q u := by
    apply Subtype.ext;funext x
    change fderiv ℝ (q • u.val) x (unit i) = q • fderiv ℝ u.val x (unit i)
    simp only [Rat.smul_def]
    rw [fderiv_const_smul (diff u x)]; rfl
  map_one_eq_zero' := by
    apply Subtype.ext;funext x
    change fderiv ℝ (fun _ : Space ι => (1:ℝ)) x (unit i) = 0
    rw [fderiv_fun_const];rfl
  leibniz' u v := by
    apply Subtype.ext;funext x
    change fderiv ℝ (u.val*v.val) x (unit i) =
      u.val x * fderiv ℝ v.val x (unit i) + v.val x * fderiv ℝ u.val x (unit i)
    rw [fderiv_mul (diff u x) (diff v x)]
    simp

lemma second (i j : ι) (u : Fun ι) (x : Space ι) :
    (deriv i (deriv j u)).val x =
      fderiv ℝ (fderiv ℝ u.val) x (unit i) (unit j) := by
  change fderiv ℝ (fun y => fderiv ℝ u.val y (unit j)) x (unit i) = _
  have hd := ((smooth u).fderiv_right (m:=∞) (by simp)).differentiable (by simp) x
  rw [fderiv_clm_apply (u:=fun _ => unit j) hd (differentiableAt_const _), fderiv_fun_const]
  simp

def chart (ι : Type) [Fintype ι] [DecidableEq ι] : Chart ι (Fun ι) where
  d := deriv
  coord i := ⟨EuclideanSpace.proj i, by
    change ContDiff ℝ ∞ (EuclideanSpace.proj (𝕜:=ℝ) i)
    exact (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff⟩
  commute i j u := by
    apply Subtype.ext;funext x
    rw [second,second]
    exact ((smooth u).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  onCoord i j := by
    apply Subtype.ext;funext x
    change fderiv ℝ (EuclideanSpace.proj (𝕜:=ℝ) j) x (unit i) =
      ((if i=j then (1 : Fun ι) else 0).val x)
    rw [ContinuousLinearMap.fderiv]
    change (EuclideanSpace.single i (1:ℝ)) j = _
    rw [PiLp.single_apply]
    split <;> split <;> first | rfl | grind

@[simp] theorem deriv_apply (i : ι) (u : Fun ι) (x : Space ι) :
    ((chart ι).d i u).val x = fderiv ℝ u.val x (unit i) := rfl

end HaefligerThurston.Smooth
