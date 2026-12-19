import RowsProduct
import Mathlib.Data.Finset.Max

/-! Running maxima up to a column of at most linear width preserve
rapidity. This is used for the complete sequence of prefixes. -/
noncomputable section
namespace HaefligerThurston.Rows
open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Assembly
open Filter Real

def short (Q : ℕ) (z : Cell) := z.2.2 ≤ Q * (z.2.1+1)

lemma short_bound {Q : ℕ} {z : Cell} (h : short Q z) (j : ℕ) :
    clock z ≤ log (Q+1:ℝ) + clock (z.1,z.2.1,j) := by
  obtain ⟨ν,r,k⟩ := z
  change k ≤ Q * (r+1) at h
  have a : ν+r+k+1 ≤ (Q+1)*(ν+r+j+1) := by
    have e := (h.trans (Nat.mul_le_mul_left Q (by omega : r+1 ≤ ν+r+j+1)))
    rw [Nat.succ_mul];omega
  change log ((↑(ν+r+k):ℝ)+1) ≤ log (Q+1:ℝ) + log ((↑(ν+r+j):ℝ)+1)
  rw [←log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity) (by exact_mod_cast a)

lemma running {a : Cell → ℝ} (h : Rates.Rapid clock a) (p : ∀ z, 0 ≤ a z) (Q : ℕ) :
    ∃ b : Cell → ℝ, Rates.Rapid clock b ∧ (∀ z, 0 ≤ b z) ∧
      ∀ z, short Q z → ∀ j ≤ z.2.2, a (z.1,z.2.1,j) ≤ b z := by
  classical
  choose k _ hi using fun z : Cell =>
    (Finset.range (z.2.2+1)).exists_max_image (fun j => a (z.1,z.2.1,j))
      ⟨0,Finset.mem_range.mpr (by omega)⟩
  let f (z : Cell) : Cell := if short Q z then (z.1,z.2.1,k z) else z
  refine ⟨a ∘ f,?_,fun z => p _,?_⟩
  · intro M hm
    obtain ⟨c,hc,b⟩ := h M hm
    refine ⟨c * exp (M*log (Q+1:ℝ)),by positivity,fun z => (b (f z)).trans ?_⟩
    rw [mul_assoc,←exp_add]
    apply mul_le_mul_of_nonneg_left _ hc
    apply exp_le_exp.mpr
    by_cases e : short Q z
    · rw [show f z = _ from ite_eq_left e]
      linarith [mul_le_mul_of_nonneg_left (short_bound e (k z)) hm.le]
    · rw [show f z = _ from ite_eq_right e]
      exact le_add_of_nonneg_left (mul_nonneg hm.le (log_nonneg (by simp)))
  · intro z e j hj
    rw [Function.comp_apply,show f z = _ from ite_eq_left e]
    exact hi z j (Finset.mem_range.mpr (by omega))

lemma price_rapid {b : Cell → ℝ} (h : Rates.Rapid clock b) (p : ∀ z, 0 ≤ b z) (n : ℕ) :
    Rates.Rapid clock (fun z => ((z.2.2+1:ℕ):ℝ) * price n * b z) := by
  apply h.cost (price_pos n).le (d:=1) zero_le_one
  intro z
  rw [one_mul,clock,wt,exp_log (by positivity), mul_comm (price n)]
  apply mul_le_mul_of_nonneg_right _ (p z)
  apply mul_le_mul_of_nonneg_right _ (price_pos n).le
  exact_mod_cast (show z.2.2+1 ≤ number z+1 by unfold number;omega)

end HaefligerThurston.Rows
