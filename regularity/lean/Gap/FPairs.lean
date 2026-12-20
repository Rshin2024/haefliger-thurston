import Gap.Base
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A supply of primitive positive columns with the first entry bounded away from zero. -/

namespace Gap.F
open Finset

private theorem inverse_square (s : ℕ) (hs : 1 ≤ s) :
    ∑ g ∈ Icc 2 s, (1 : ℝ) / (g : ℝ)^2 ≤ 3/4 := by
  have bound (k : ℕ) :
      ∑ g ∈ Icc 2 (k+2), (1 : ℝ) / (g : ℝ)^2 ≤ 3/4 - 1/((k:ℝ)+2) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show k.succ + 2 = (k+2)+1 by omega, Finset.sum_Icc_succ_top (by omega)]
      apply (add_le_add_left ih _).trans
      push_cast
      field_simp
      linarith
  by_cases h : s = 1
  · subst s
    norm_num
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s-2, by omega⟩
  exact (bound k).trans (sub_le_self _ (by positivity))

private theorem square_count (s : ℕ) (hs : 1 ≤ s) :
    4 * (∑ g ∈ Icc 2 s, (s / g)^2) ≤ 3 * s^2 := by
  have h : ((∑ g ∈ Icc 2 s, (s / g)^2 : ℕ) : ℝ) ≤ (s : ℝ)^2 * (3/4) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (inverse_square s hs) (sq_nonneg (s:ℝ)))
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg => ?_
    have hg0 : 0 < (g:ℝ) := by
      exact_mod_cast (show 0 < g by have := (mem_Icc.mp hg).1; omega)
    have hdiv : ((s / g : ℕ) : ℝ) ≤ (s:ℝ) / g :=
      (le_div_iff₀ hg0).mpr (by exact_mod_cast Nat.div_mul_le_self s g)
    rw [Nat.cast_pow, ← mul_div_assoc, mul_one, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) hdiv _
  have h' : (4:ℝ) * ((∑ g ∈ Icc 2 s, (s / g)^2 : ℕ) : ℝ) ≤ 3 * (s:ℝ)^2 := by
    linarith
  exact_mod_cast h'

private def multiples (s g : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 (s/g)) ×ˢ (Icc 1 (s/g))).image (fun q => (q.1*g, q.2*g))

private theorem count_multiples (s g : ℕ) : (multiples s g).card ≤ (s/g)^2 := by
  unfold multiples
  exact card_image_le.trans (by simp [sq])

private theorem bad_pair (s : ℕ) (q : ℕ × ℕ)
    (h₁ : q.1 ∈ Icc 1 s) (h₂ : q.2 ∈ Icc 1 s) (h : ¬Nat.Coprime q.1 q.2) :
    q ∈ (Icc 2 s).biUnion (multiples s) := by
  obtain ⟨ha, ha'⟩ := mem_Icc.mp h₁
  obtain ⟨hb, hb'⟩ := mem_Icc.mp h₂
  let g := Nat.gcd q.1 q.2
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hga : g ∣ q.1 := Nat.gcd_dvd_left _ _
  have hgb : g ∣ q.2 := Nat.gcd_dvd_right _ _
  have hna : g ≤ q.1 := Nat.le_of_dvd ha hga
  have hnb : g ≤ q.2 := Nat.le_of_dvd hb hgb
  have hg1 : g ≠ 1 := h
  refine mem_biUnion.mpr ⟨g, mem_Icc.mpr ⟨by omega, hna.trans ha'⟩, ?_⟩
  refine mem_image.mpr ⟨(q.1/g, q.2/g), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · exact mem_Icc.mpr ⟨Nat.div_pos hna hg, Nat.div_le_div_right ha'⟩
  · exact mem_Icc.mpr ⟨Nat.div_pos hnb hg, Nat.div_le_div_right hb'⟩
  · exact Prod.ext (Nat.div_mul_cancel hga) (Nat.div_mul_cancel hgb)

/-- Count the square, excluding a narrow strip and the union of all proper grids. -/
theorem pairs (s : ℕ) (hs : 1 ≤ s) :
    ∃ T : Finset (ℕ × ℕ), s^2 ≤ 8 * T.card ∧
      ∀ q ∈ T, 0 < q.1 ∧ s ≤ 8*q.1 ∧ q.1 ≤ s ∧ 0 < q.2 ∧ q.2 ≤ s ∧
        Nat.Coprime q.1 q.2 := by
  let box := (Icc 1 s) ×ˢ (Icc 1 s)
  let strip := (Icc 1 (s/8)) ×ˢ (Icc 1 s)
  let bad := (Icc 2 s).biUnion (multiples s)
  let T := box \ (strip ∪ bad)
  refine ⟨T, ?_, ?_⟩
  · have hbad : 4 * bad.card ≤ 3 * s^2 := by
      apply le_trans _ (square_count s hs)
      exact Nat.mul_le_mul_left 4 (card_biUnion_le.trans
        (Finset.sum_le_sum fun g _ => count_multiples s g))
    have hstrip : 8 * strip.card ≤ s^2 := by
      simp only [strip, card_product, Nat.card_Icc, Nat.add_sub_cancel, sq]
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right s (by omega)
    have hbox : box.card = s^2 := by simp [box, sq]
    have hset : box ⊆ T ∪ (strip ∪ bad) := by
      intro q hq
      by_cases hq' : q ∈ strip ∪ bad
      · exact mem_union_right _ hq'
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hq,hq'⟩)
    have hcard : box.card ≤ T.card + (strip.card + bad.card) :=
      (card_le_card hset).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le strip bad) _))
    omega
  · intro q hq
    obtain ⟨hq, hn⟩ := mem_sdiff.mp hq
    obtain ⟨ha,hb⟩ := mem_product.mp hq
    obtain ⟨ha₀,ha₁⟩ := mem_Icc.mp ha
    obtain ⟨hb₀,hb₁⟩ := mem_Icc.mp hb
    refine ⟨ha₀, ?_, ha₁, hb₀, hb₁, ?_⟩
    · by_contra hc
      exact hn (mem_union_left _ (mem_product.mpr ⟨mem_Icc.mpr ⟨ha₀,by omega⟩,hb⟩))
    · by_contra hbad
      exact hn (mem_union_right _ (bad_pair s q ha hb hbad))

end Gap.F
