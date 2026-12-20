import FiniteCritical.CompactGroup
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

/-! Fixed-order supremum estimates on displacements of actual smooth
diffeomorphisms. No completion of a group of maps is used. -/
noncomputable section
namespace FiniteOrderTools.Rapid
open Metric Filter Topology
open scoped ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def At (f : E → F) (n : ℕ) (x : E) (c : ℝ) :=
  ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ c

def Size (f : E → F) (n : ℕ) (c : ℝ) := ∀ x, At f n x c

variable {n : ℕ} {x : E} {f g : E → F} {a b : ℝ}

lemma At.mono (h : At f n x a) {m : ℕ} (hm : m ≤ n) (e : a ≤ b) : At f m x b :=
  fun i hi => (h i (hi.trans hm)).trans e

lemma At.nonneg (h : At f n x a) : 0 ≤ a :=
  (norm_nonneg _).trans (h 0 (Nat.zero_le _))

lemma At.value (h : At f n x a) : ‖f x‖ ≤ a := by
  simpa only [norm_iteratedFDeriv_zero] using h 0 (Nat.zero_le _)

lemma At.next (h : At f (n+1) x a) : At (fderiv ℝ f) n x a := by
  intro i hi
  rw [norm_iteratedFDeriv_fderiv]
  exact h _ (Nat.succ_le_succ hi)

lemma At.add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : At f n x a) (k : At g n x b) : At (f+g) n x (a+b) := by
  intro i hi
  rw [iteratedFDeriv_add (i:=i) (hf.of_le (by simp))
    (hg.of_le (by simp)),Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (h _ hi) (k _ hi))

lemma id_bound (k : ℕ) (hk : 1 ≤ k) (x : E) :
    ‖iteratedFDeriv ℝ k (id : E → E) x‖ ≤ 1 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [←norm_iteratedFDeriv_fderiv]
    have he : fderiv ℝ (id : E → E) = (fun _ => ContinuousLinearMap.id ℝ E) := by
      funext;rw [fderiv_id]
    rw [he]
    by_cases e : k=0
    · rw [e,norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.norm_id_le
    · rw [iteratedFDeriv_const_of_ne e]
      simp

lemma move_plus (g : Diff E) : act g = move g + id := by
  rw [move,sub_add_cancel]

lemma act_bound {u : Diff E} (h : At (move u) n x a) (i : ℕ)
    (hi : 1 ≤ i) (hn : i ≤ n) : ‖iteratedFDeriv ℝ i (act u) x‖ ≤ (a+1)^i := by
  rw [move_plus,iteratedFDeriv_add ((smooth_move _).of_le (by simp)) contDiff_id,Pi.add_apply]
  apply (norm_add_le _ _).trans
  apply (add_le_add (h i hn) (id_bound i hi _)).trans
  exact le_self_pow₀ (le_add_of_nonneg_left h.nonneg) (by omega : i ≠ 0)

lemma At.compose {u : Diff E} (hf : ContDiff ℝ ∞ f)
    (h : At f n (act u x) b) (k : At (move u) n x a) :
    At (f ∘ act u) n x (n.factorial*b*(a+1)^n) := by
  intro i hi
  apply (norm_iteratedFDeriv_comp_le (n:=i) hf (smooth u)
    (by simp) x (h.mono hi le_rfl) (fun j hj e => act_bound k j hj (e.trans hi))).trans
  have hb := h.nonneg
  have ha := k.nonneg
  have hh : (i.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
  exact mul_le_mul (mul_le_mul_of_nonneg_right hh hb)
    (pow_le_pow_right₀ (by linarith) hi) (by positivity) (by positivity)

lemma Size.mul {u v : Diff E} (hu : Size (move u) n a) (hv : Size (move v) n b) :
    Size (move (u*v)) n (n.factorial*a*(b+1)^n+b) := by
  rw [move_mul]
  intro x
  exact At.add ((smooth_move u).comp (smooth v)) (smooth_move v)
    (At.compose (smooth_move u) (hu _) (hv x)) (hv x)

end FiniteOrderTools.Rapid
