import FiniteDirect.Order
import FiniteDirect.RankOneCorner
import FiniteDirect.LineArcModel

/-! The scalar of a frame on the real line, with its locally constant sign. -/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.RankOne
open LineArc Filter
open scoped Topology unitInterval

abbrev G := MatrixAt 1
abbrev EndL := L →L[ℝ] L

def factor (A : EndL) := coord (A (coord.symm 1))

lemma scalar_apply (A : EndL) (x : L) : coord (A x) = coord x * factor A := by
  have e : (coord x) • coord.symm 1 = x := by
    apply coord.injective
    rw [map_smul,coord.apply_symm_apply,smul_eq_mul,mul_one]
  calc
    _ = coord (A ((coord x) • coord.symm 1)) := congrArg (fun y => coord (A y)) e.symm
    _ = _ := by rw [map_smul,map_smul]; rfl

lemma slope_ne (M : G) : factor M.val ≠ 0 := by
  intro h
  have e := coord.injective (h.trans (map_zero coord).symm)
  have i : Function.Injective M.val := (ContinuousLinearEquiv.ofUnit M).injective
  have eq := i (e.trans (map_zero M.val).symm)
  exact one_ne_zero (coord.symm.injective (eq.trans (map_zero coord.symm).symm))

lemma factor_unit {A : EndL} (h : factor A ≠ 0) : IsUnit A := by
  apply Front.unit_of_injective
  intro x y e
  have g := congrArg coord e
  rw [scalar_apply,scalar_apply] at g
  exact coord.injective (mul_right_cancel₀ h g)

lemma slope_cont : Continuous (fun M : G => factor M.val) :=
  coord.continuous.comp (Units.continuous_val.clm_apply continuous_const)

def negative (M : G) : Bool := decide (factor M.val < 0)

lemma sign_local (M : G) : ∀ᶠ N in 𝓝 M, negative N = negative M := by
  rcases lt_or_gt_of_ne (slope_ne M) with h | h
  · filter_upwards [(isOpen_lt slope_cont continuous_const).mem_nhds h] with N hN
    simp [negative,h,hN]
  · filter_upwards [(isOpen_lt continuous_const slope_cont).mem_nhds h] with N hN
    simp [negative,h.not_gt,(show 0 < factor N.val from hN).not_gt]

def normal : Bool → G
  | false => 1
  | true => -1

lemma slope_one : factor (normal false).val = 1 := coord.apply_symm_apply _

lemma slope_neg : factor (normal true).val = -1 := by
  change coord (-(coord.symm 1)) = -1
  rw [map_neg,coord.apply_symm_apply]

@[simp] lemma negative_normal (b : Bool) : negative (normal b) = b := by
  cases b
  · simp [negative,slope_one]
  · simp [negative,slope_neg]

lemma locally_constant {T : Type} [TopologicalSpace T] (f : Bool → T) :
    Continuous (fun M : G => f (negative M)) := by
  apply continuous_iff_continuousAt.mpr
  intro M
  apply (continuousAt_const (y:=f (negative M))).congr_of_eventuallyEq
  exact (sign_local M).mono fun _ e => congrArg f e

end FiniteOrderTools.FiniteGerms.RankOne
