import FiniteDirect.Order
import FiniteDirect.BoxBrick
import FiniteDirect.GermBasic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A single smooth coordinate from Euclidean space to an open rectangle. -/
noncomputable section
namespace FiniteTransport.Box
open Plaque Filter
open scoped Topology ContDiff

variable {n k m j : ℕ} {R S : Region n} {T U W : Data n k}

open FiniteOrderTools Strip

namespace Logistic
open Real

def down (l u t : ℝ) : ℝ := (l + u * exp t) / (1 + exp t)
def up (l u z : ℝ) : ℝ := log ((z - l) / (u - z))

lemma less {l u : ℝ} (h : l < u) (t : ℝ) : l < down l u t ∧ down l u t < u := by
  unfold down
  have e := exp_pos t
  have hd : 0 < 1 + exp t := by positivity
  rw [lt_div_iff₀ hd,div_lt_iff₀ hd]
  constructor
  · linarith [mul_lt_mul_of_pos_right h e]
  · linarith

lemma up_down {l u : ℝ} (h : l < u) (t : ℝ) : up l u (down l u t) = t := by
  have hf : (down l u t - l) / (u - down l u t) = exp t := by
    apply (div_eq_iff (sub_pos.mpr (less h t).2).ne').mpr
    unfold down
    have hd : 0 < 1 + exp t := by positivity
    field_simp
    ring
  unfold up
  rw [hf,log_exp]

lemma down_up {l u z : ℝ} (h : l < z ∧ z < u) : down l u (up l u z) = z := by
  have e := div_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)
  have ht : 0 < 1 + (z - l) / (u - z) := by positivity
  unfold down up
  rw [exp_log e]
  apply (div_eq_iff ht.ne').mpr
  have he := sub_pos.mpr h.2
  field_simp
  ring

variable (l u : Fin n → ℝ)

def inside (l u : Fin n → ℝ) := {z : E n | ∀ i, l i < z i ∧ z i < u i}
def compress (x : E n) : E n := WithLp.toLp 2 fun i => down (l i) (u i) (x i)
def expand (z : E n) : E n := WithLp.toLp 2 fun i => up (l i) (u i) (z i)

variable [FiniteDirect.Regularity]

lemma open_inside : IsOpen (inside l u) := by
  unfold inside
  rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  have h : ContDiff ℝ FiniteDirect.order (fun x : E n => x i) := contDiff_piLp_apply 2
  exact (isOpen_lt continuous_const h.continuous).inter
    (isOpen_lt h.continuous continuous_const)

lemma compress_smooth : ContDiff ℝ FiniteDirect.order (compress l u) := by
  apply (contDiff_piLp 2).mpr
  intro i
  have h : ContDiff ℝ FiniteDirect.order (fun x : E n => x i) := contDiff_piLp_apply 2
  change ContDiff ℝ FiniteDirect.order (fun x : E n => (l i + u i * exp (x i)) / (1 + exp (x i)))
  exact (contDiff_const.add (contDiff_const.mul h.exp)).div
    (contDiff_const.add h.exp) (fun x => (add_pos zero_lt_one (exp_pos (x i))).ne')

lemma expand_smooth : ContDiffOn ℝ FiniteDirect.order (expand l u) (inside l u) := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  have h : ContDiffOn ℝ FiniteDirect.order (fun x : E n => x i) (inside l u) := contDiffOn_piLp_apply 2
  change ContDiffOn ℝ FiniteDirect.order (fun x : E n => log ((x i - l i)/(u i - x i))) (inside l u)
  apply ContDiffOn.log
  · exact (h.sub contDiffOn_const).div (contDiffOn_const.sub h)
      (fun x hx => (sub_pos.mpr (hx i).2).ne')
  · exact fun x hx => (div_pos (sub_pos.mpr (hx i).1) (sub_pos.mpr (hx i).2)).ne'

def chart (h : ∀ i, l i < u i) : FiniteGerms.Chart (E n) where
  map :=
    { toFun := compress l u
      invFun := expand l u
      source := Set.univ
      target := inside l u
      map_source' x _ i := less (h i) (x i)
      map_target' x _ := Set.mem_univ _
      left_inv' x _ := by ext i; exact up_down (h i) (x i)
      right_inv' x hx := by ext i; exact down_up (hx i)
      continuousOn_toFun := (compress_smooth l u).continuous.continuousOn
      continuousOn_invFun := (expand_smooth l u).continuousOn
      open_source := isOpen_univ
      open_target := open_inside l u }
  smooth := (compress_smooth l u).contDiffOn
  back := expand_smooth l u

end Logistic

end FiniteTransport.Box
