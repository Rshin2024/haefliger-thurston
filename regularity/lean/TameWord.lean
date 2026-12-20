import TameReverse
import Sum

/-! Tame high-order bounds on a word of arbitrary length. The
smallness test depends only on that length and the first derivative
budget, even when the high derivatives are very large. -/
noncomputable section
namespace HaefligerThurston.Tame
open HaefligerThurston.Rapid HaefligerThurston.Summation
open scoped commutatorElement
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def fee (n : ℕ) := chain (n+1) * 2^(n+1)
lemma fee_ge (n : ℕ) : 1 ≤ fee n :=
  one_le_mul_of_one_le_of_one_le (chain_ge _) (one_le_pow₀ (by norm_num))

lemma Bound.product (n : ℕ) {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (l : List (Diff E)) (h : ∀ g ∈ l, Bound t n g a)
    (k : l.length * fee n * a ≤ 1) :
    Bound t n l.prod (l.length * fee n * a) := by
  have p := fee_ge n
  induction l with
  | nil =>
    rw [List.prod_nil,List.length_nil,Nat.cast_zero,zero_mul,zero_mul]
    exact Bound.one
  | cons g l ih =>
    have v := h _ (List.mem_cons_self ..)
    rw [List.length_cons,Nat.cast_succ] at k ⊢
    have z := (show (l.length:ℝ)*fee n*a ≤ (l.length+1:ℝ)*fee n*a by gcongr;linarith).trans k
    have u := ih (fun g hg => h _ (List.mem_cons_of_mem _ hg)) z
    rw [List.prod_cons]
    apply (v.mul ht u).mono le_rfl
    have b := chain_ge (n+1)
    have c : (l.length * fee n*a+1)^(n+1) ≤ (2:ℝ)^(n+1) := by
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ chain (n+1)*a*2^(n+1)+l.length * fee n*a := by gcongr
      _ = _ := by unfold fee;ring

def wordCost (n : ℕ) := fee n * (invCost n * cost n)
lemma wordCost_ge (n : ℕ) : 1 ≤ wordCost n :=
  one_le_mul_of_one_le_of_one_le (fee_ge _)
    (one_le_mul_of_one_le_of_one_le (invCost_ge _) (cost_ge _))

variable [ProperSpace E] {a M : ℝ}

def Letter (a M : ℝ) (n : ℕ) (g : Diff E) :=
  (gauge g 1 ≤ a ∧ gauge g (n+1) ≤ M) ∨ (gauge g⁻¹ 1 ≤ a ∧ gauge g⁻¹ (n+1) ≤ M)

theorem word (n : ℕ) (ha : 0 < a) (hm : a ≤ M) (l : List (Diff E))
    (h : ∀ g ∈ l, Letter a M n g)
    (k : (l.length+1:ℝ)*wordCost n*a ≤ 1) :
    gauge l.prod (n+1) ≤ l.length * wordCost n * M := by
  have p := fee_ge n
  have u := invCost_ge n
  have q := cost_ge n
  obtain ⟨t,ht,hu,e,z⟩ := common E n ha hm
  have c : invCost n*(cost n*a) ≤ 1 := by
    apply le_trans _ k
    rw [wordCost,←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (by simp) p)) ha.le
  have b (g : Diff E) (hg : g ∈ l) : Bound t n g (invCost n*(cost n*a)) := by
    rcases h _ hg with ⟨i,j⟩ | ⟨i,j⟩
    · exact (z g i j).mono le_rfl (le_mul_of_one_le_left (by positivity) u)
    · simpa only [inv_inv] using (z _ i j).inverse ht c
  have d : l.length * fee n * (invCost n*(cost n*a)) = l.length * wordCost n * a :=
    by unfold wordCost;ring
  have e' : l.length * fee n * (invCost n*(cost n*a)) ≤ 1 := by
    rw [d]
    have v := wordCost_ge n
    apply le_trans _ k
    gcongr;linarith
  have r := Bound.product n ht (by positivity : 0 ≤ invCost n*(cost n*a)) l b e'
  apply gauge_le
  apply r.unscale ht hu
  rw [d,mul_assoc _ M]
  exact mul_le_mul_of_nonneg_left e (mul_nonneg (by positivity) (zero_le_one.trans (wordCost_ge n)))

end HaefligerThurston.Tame
