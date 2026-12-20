import SlitReserved
import FactorPartitions

/-!
# Pointwise inverse estimates without compact spatial support

Split off the single-block partition in the iterated chain rule.
It is the only term that involves the new inverse order. Absorb
it with the uniform first-derivative threshold one half.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Analysis
open Rapid Factor.Partitions
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {f g : E → E} {x : E} {a b c : ℝ}

lemma lower_block (h : 0 < n) (C : OrderedFinpartition n) (hc : C ≠ whole n h) (i : Fin C.length) :
    C.partSize i < n := by
  have h₀ : C.length ≠ 1 := fun e => hc (whole_unique h C e)
  have h₁ := C.length_pos h
  have hs := Finset.single_le_sum (f:=fun j => C.partSize j-1)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have := drop C
  omega

def piece (n : ℕ) (f g : E → E) (x : E) (C : OrderedFinpartition n) :=
  C.compAlongOrderedFinpartition (iteratedFDeriv ℝ C.length f (g x))
    (fun i => iteratedFDeriv ℝ (C.partSize i) g x)

lemma split (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (f ∘ g) x = ∑ C, piece n f g x C := by
  rw [iteratedFDeriv_comp hf.contDiffAt hg.contDiffAt (by simp)]
  rfl

lemma top (h : 0 < n) (hf : ‖fderiv ℝ f (g x)‖ ≤ a) :
    ‖piece n f g x (whole n h)‖ ≤ a * ‖iteratedFDeriv ℝ n g x‖ := by
  apply ((whole n h).norm_compAlongOrderedFinpartition_le _ _).trans
  change ‖iteratedFDeriv ℝ 1 f (g x)‖ * (∏ _ : Fin 1, ‖iteratedFDeriv ℝ n g x‖) ≤ _
  rw [norm_iteratedFDeriv_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_one]
  exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)

lemma bottom (h : 0 < n) (hf : At f n (g x) c)
    (hb : 1 ≤ b) (hd : ∀ i : ℕ, 0 < i → i < n → ‖iteratedFDeriv ℝ i g x‖ ≤ b)
    (C : OrderedFinpartition n) (hc : C ≠ whole n h) : ‖piece n f g x C‖ ≤ c * b^n := by
  apply (C.norm_compAlongOrderedFinpartition_le _ _).trans
  apply mul_le_mul (hf C.length C.length_le) _ (by positivity) hf.nonneg
  apply (Finset.prod_le_prod (s:=Finset.univ)
    (fun i _ => norm_nonneg (iteratedFDeriv ℝ (C.partSize i) g x))
    (fun i _ => hd _ (C.partSize_pos i) (lower_block h C hc i))).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_le_pow_right₀ hb C.length_le

def count (n : ℕ) : ℝ := Fintype.card (OrderedFinpartition n)

lemma count_nn (n : ℕ) : 0 ≤ count n := Nat.cast_nonneg _

lemma chain_estimate (n : ℕ) (h : 0 < n) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : At f n (g x) c) (he : ‖fderiv ℝ f (g x)‖ ≤ a)
    (hb : 1 ≤ b) (hd : ∀ i : ℕ, 0 < i → i < n → ‖iteratedFDeriv ℝ i g x‖ ≤ b) :
    ‖iteratedFDeriv ℝ n (f ∘ g) x‖ ≤
      a * ‖iteratedFDeriv ℝ n g x‖ + count n * (c * b^n) := by
  classical
  rw [split hf hg]
  apply (norm_sum_le _ _).trans
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (whole n h))]
  apply add_le_add (top h he)
  apply (Finset.sum_le_sum (fun C hC => bottom h hc hb hd C (Finset.mem_erase.mp hC).1)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have hm := hc.nonneg
  have hl := zero_le_one.trans hb
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)

end HaefligerThurston.ThinArray.Slit.Analysis
