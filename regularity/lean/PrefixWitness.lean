import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-!
# Effective bandwidth of formal Fourier witnesses

The frequency space can be integer coordinate vectors with the maximum
norm. Coefficients may be complex vectors with any compatible norm.
The formal time degree and the final accuracy are deliberately separate.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Witness
open Finset
variable {K E : Type} [NormedAddCommGroup K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N a c b : ℕ} {t H h R : ℝ} {k : K}

abbrev Series (K E : Type) := ℕ → K → E
def body (t : ℝ) (c : ℕ) (X : Series K E) (k : K) :=
  ∑ j ∈ Ico 1 c, t^j • X j k

def Cut (t H h R : ℝ) (N a : ℕ) (X : K → E) :=
  (∀ k, ‖X k‖ ≤ R) ∧
  (∀ k, a*h < ‖k‖ → ‖X k‖ ≤ t^(N-a)*R) ∧
  (∀ k, a*H < ‖k‖ → X k = 0)

def Fits (t H h R : ℝ) (N c : ℕ) (X : Series K E) :=
  ∀ j ∈ Ico 1 c, Cut t H h R N j (X j)

def Band (H : ℝ) (a : ℕ) (k : K) := ‖k‖ ≤ a*H ∧ (a=1 ∨ (a-1:ℝ)*H < ‖k‖)

open Classical in
def assign (t H : ℝ) (W : K → E) (a : ℕ) (k : K) :=
  if Band H a k then (t^a)⁻¹ • W k else 0

lemma Band.after (hH : 0 ≤ H) (h : Band H a k) (hb : 1 ≤ b) (he : b < a) :
    b*H < ‖k‖ := by
  rcases h.2 with h|h
  · omega
  exact (mul_le_mul_of_nonneg_right (by
    have ht : (b:ℝ)+1 ≤ a := by exact_mod_cast he
    linarith) hH).trans_lt h

lemma Band.unique (hH : 0 ≤ H) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : Band H a k) (e : Band H b k) :
    a = b := by
  rcases lt_trichotomy a b with l|l|l
  · exact False.elim ((e.after hH ha l).not_ge h.1)
  · exact l
  · exact False.elim ((h.after hH hb l).not_ge e.1)

lemma band_exists (hN : 2 ≤ N) (hk : ‖k‖ ≤ ((N-1:ℕ):ℝ) * H) :
    ∃ a ∈ Ico 1 N, Band H a k := by
  let P := fun a : ℕ => 1 ≤ a ∧ ‖k‖ ≤ a*H
  have e : ∃ a, P a := ⟨N-1,by omega,hk⟩
  let a := Nat.find e
  have ha : P a := Nat.find_spec e
  have hu : a ≤ N-1 := Nat.find_min' e (show P (N-1) from ⟨by omega,hk⟩)
  refine ⟨a,mem_Ico.mpr ⟨ha.1,by omega⟩,ha.2,?_⟩
  by_cases h : a = 1
  · exact Or.inl h
  right
  have h1 := ha.1
  rw [←Nat.cast_pred h1]
  exact lt_of_not_ge (fun g => (Nat.find_min e (show a-1<a by omega)) ⟨by omega,g⟩)

omit [NormedAddCommGroup K] in
lemma body_bound {X : Series K E} (hR : 0 ≤ R)
    (hb : ∀ j ∈ Ico 1 c, ‖t^j • X j k‖ ≤ R) :
    ‖body t c X k‖ ≤ c * R := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ _ hb).trans
  rw [nsmul_eq_mul,Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hR

namespace Fits
variable {X : Series K E} (u : Fits t H h R N c X)
include u

lemma tail (ht : 0 < t) (hr : 0 ≤ R) (hh : 0 ≤ h)
    (hc : c ≤ N) (hk : c*h < ‖k‖) : ‖body t c X k‖ ≤ c * (t^N*R) := by
  apply body_bound (by positivity)
  intro j hj
  have h1 := (mem_Ico.mp hj).2.le
  have h2 : j*h < ‖k‖ := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) hh).trans_lt hk
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos ht j)]
  apply (mul_le_mul_of_nonneg_left ((u j hj).2.1 k h2) (pow_nonneg ht.le _)).trans
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (h1.trans hc)]

lemma clear (hH : 0 ≤ H) (hk : ((c-1:ℕ):ℝ)*H < ‖k‖) : body t c X k = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have h1 := (mem_Ico.mp hj).2
  rw [(u j hj).2.2 k ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (show j ≤ c-1 by omega)) hH).trans_lt hk),smul_zero]

lemma shell (ht : 0 < t) (ht' : t ≤ 1) (hr : 0 ≤ R) (hH : 0 ≤ H)
    (hk : Band H a k) : ‖body t c X k‖ ≤ c * (t^a*R) := by
  apply body_bound (by positivity)
  intro j hj
  by_cases hja : j < a
  · rw [(u j hj).2.2 k (hk.after hH (mem_Ico.mp hj).1 hja),smul_zero,norm_zero]
    positivity
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos ht _)]
  exact mul_le_mul (pow_le_pow_of_le_one ht.le ht' (le_of_not_gt hja)) ((u j hj).1 k)
    (norm_nonneg _) (by positivity)

end Fits
end HaefligerThurston.Prefix.Witness
