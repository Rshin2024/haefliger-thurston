import ThinScalePositive
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Simultaneous elementary operations with controlled coefficients

Coordinates use the maximum norm. The class of generated families
requires a single finite expression for the whole indexed family.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Rows
open Rapid Set

variable {I J : Type} [Fintype J] [DecidableEq J] {a : Weight I}

abbrev Vec (J : Type) := J → ℝ
abbrev Form (J : Type) [Fintype J] := Vec J →L[ℝ] ℝ
abbrev Operator (J : Type) := Vec J →ₗ[ℝ] Vec J

def unit (j : J) : Vec J := Pi.single j 1

omit [Fintype J] in
@[simp] lemma same (j : J) : unit j j = 1 := by simp [unit]

omit [Fintype J] in
lemma other {j k : J} (h : k ≠ j) : unit j k = 0 := by simp [unit,h]

omit [DecidableEq J] in
lemma entry (x : Vec J) (j : J) : |x j| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm x j

lemma norm_unit (j : J) : ‖unit j‖ = 1 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    by_cases h : k = j
    · rw [h,same,norm_one]
    rw [other h,norm_zero]
    exact zero_le_one
  simpa using entry (unit j) j

lemma ext_column {f g : Operator J} (he : ∀ j, f (unit j) = g (unit j)) : f = g := by
  apply (Pi.basisFun ℝ J).ext
  intro j
  rw [Pi.basisFun_apply]
  exact he _

lemma expand (x : Vec J) : x = ∑ j, x j • unit j := by
  funext k
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · simp
  intro j _ hj
  simp [other (Ne.symm hj)]

def coord (j : J) : Form J := ContinuousLinearMap.proj j

omit [DecidableEq J] in
lemma coord_norm (j : J) : ‖coord j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact norm_le_pi_norm x j

def addRow (j : J) (L : Form J) : Operator J :=
  LinearMap.transvection L.toLinearMap (unit j)

lemma addRow_apply (j : J) (L : Form J) (x : Vec J) :
    addRow j L x = x + L x • unit j := rfl

lemma addRow_hit (j : J) (L : Form J) (x : Vec J) :
    addRow j L x j = x j + L x := by simp [addRow_apply]

lemma addRow_miss {j k : J} (h : k ≠ j) (L : Form J) (x : Vec J) :
    addRow j L x k = x k := by simp [addRow_apply,other h]

def rankOne (j : J) (L : Form J) (d : ℝ) : Operator J := addRow j ((d-1) • L)

lemma rankOne_apply (j : J) (L : Form J) (d : ℝ) (x : Vec J) :
    rankOne j L d x = x + ((d-1)*L x) • unit j := rfl

inductive Generated (a : Weight I) : (I → Operator J) → Prop where
  | refl : Generated a (fun _ => LinearMap.id)
  | step (j : J) (L : I → Form J) (d : I → ℝ)
      (hl : Moderate a.val (fun i => ‖L i‖)) (hs : ∀ i, L i (unit j) = 1)
      (hd : Positive a d) : Generated a (fun i => rankOne j (L i) (d i))
  | mul {f g : I → Operator J} (h : Generated a f) (k : Generated a g) :
      Generated a (fun i => (f i).comp (g i))

lemma constant_positive (a : Weight I) {t : ℝ} (ht : 0 < t) : Positive a (fun _ => t) :=
  ⟨fun _ => ht,Moderate.const _ ht.le,Moderate.const _ (inv_pos.mpr ht).le⟩

end HaefligerThurston.ThinArray.Internal.Rows
