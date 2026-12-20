import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Composing the weighted partitions

A function α → β records the part of each input and allows empty parts.
The constants below depend only on stage bounds and the intermediate
arity. They do not depend on the input weights or base scale.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq β] [DecidableEq γ]

def gather (f : α → β) (x : α → ℤ) (j : β) : ℤ := ∑ i with f i = j, x i

lemma gather_sum (f : α → β) (x : α → ℤ) : ∑ j, gather f x j = ∑ i, x i :=
  Finset.sum_fiberwise Finset.univ f x

omit [Fintype γ] in
lemma gather_twice (f : α → β) (g : β → γ) (x : α → ℤ) (k : γ) :
    gather g (gather f x) k = gather (g ∘ f) x k := by
  unfold gather
  rw [Finset.sum_fiberwise_eq_sum_filter]
  simp

omit [Fintype β] in
lemma gather_empty {f : α → β} (x : α → ℤ) {j : β} (e : ∀ i, f i ≠ j) :
    gather f x j = 0 := by simp [gather,e]

omit [Fintype β] in
lemma gather_lower {f : α → β} {x : α → ℤ} {j : β} {a : ℤ}
    (ha : 0 ≤ a) (h : ∀ i, f i = j → a ≤ x i) {i : α} (hi : f i = j) :
    a ≤ gather f x j := by
  apply le_trans (h i hi)
  exact Finset.single_le_sum (fun l hl => ha.trans (h l (Finset.mem_filter.mp hl).2))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)

omit [Fintype β] in
lemma gather_upper {x : α → ℤ} {C : ℤ} (hC : 0 ≤ C) (h : ∀ i, x i ≤ C)
    (f : α → β) (j : β) : gather f x j ≤ Fintype.card α * C := by
  have a := Finset.sum_le_sum (s := Finset.univ.filter (fun i => f i = j))
    (fun i _ => h i)
  refine a.trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hC

structure Transfer (x : α → ℤ) (y : β → ℤ) (a C : ℤ) where
  send : α → β
  shift : β → ℤ
  formula : ∀ j, y j = gather send x j + a * shift j
  cancels : ∑ j, shift j = 0
  lower : ∀ j, -C ≤ shift j
  upper : ∀ j, shift j ≤ C
  empty : ∀ j, (∀ i, send i ≠ j) → 1 ≤ shift j

namespace Transfer

variable {x : α → ℤ} {y : β → ℤ} {z : γ → ℤ} {a b C D m : ℤ}

theorem total (T : Transfer x y a C) : ∑ j, y j = ∑ i, x i := by
  simp_rw [T.formula]
  rw [Finset.sum_add_distrib,gather_sum,← Finset.mul_sum,T.cancels,mul_zero,add_zero]

theorem positive (T : Transfer x y a C) (ha : 0 ≤ a) (hb : (C+1)*a ≤ b)
    (hx : ∀ i, b ≤ x i) (hC : 0 ≤ C) (j : β) : a ≤ y j := by
  rw [T.formula]
  by_cases e : ∀ i, T.send i ≠ j
  · rw [gather_empty x e,zero_add]
    exact le_mul_of_one_le_right ha (T.empty j e)
  · push Not at e
    obtain ⟨i,hi⟩ := e
    have b0 := (mul_nonneg (by omega : 0 ≤ C+1) ha).trans hb
    have h1 := gather_lower (x := x) b0 (fun l _ => hx l) hi
    have h2 := mul_le_mul_of_nonneg_left (T.lower j) ha
    linarith

/-- Choose the earlier scale m times the later scale. The total allowance
D for the later stage is strictly smaller than m. This works even when
several earlier empty slots are merged in the later stage. -/
def compose (A : Transfer x y (a*m) C) (B : Transfer y z a D)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hm : D < m) :
    Transfer x z a (m * (Fintype.card β * C) + D) where
  send := B.send ∘ A.send
  shift k := m * gather B.send A.shift k + B.shift k
  formula k := by
    rw [B.formula]
    have e : gather B.send y k =
        gather B.send (gather A.send x) k + (a*m) * gather B.send A.shift k := by
      unfold gather
      simp_rw [A.formula]
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      rfl
    rw [e,gather_twice]
    ring
  cancels := by rw [Finset.sum_add_distrib,← Finset.mul_sum,gather_sum,A.cancels,B.cancels,
                     mul_zero,zero_add]
  lower k := by
    have e := gather_upper (x := fun i => -A.shift i) hC (fun i => neg_le.mp (A.lower i))
      B.send k
    have hneg : gather B.send (fun i => -A.shift i) k = -gather B.send A.shift k := by
      simp [gather]
    rw [hneg] at e
    have q := mul_le_mul_of_nonneg_left e (by omega : 0 ≤ m)
    linarith [B.lower k]
  upper k := add_le_add (mul_le_mul_of_nonneg_left
    (gather_upper hC A.upper B.send k) (by omega)) (B.upper k)
  empty k e := by
    by_cases q : ∀ i, B.send i ≠ k
    · rw [gather_empty _ q,mul_zero,zero_add]
      exact B.empty k q
    · push Not at q
      obtain ⟨i,hi⟩ := q
      have h : ∀ l, B.send l = k → 1 ≤ A.shift l := by
        intro l hl
        refine A.empty l ?_
        intro r hr
        exact e r (by rw [Function.comp_apply,hr,hl])
      have c := gather_lower (x := A.shift) (by decide : (0 : ℤ) ≤ 1) h hi
      have b := le_mul_of_one_le_right (by omega : 0 ≤ m) c
      have d := B.lower k
      omega

end Transfer
end
end HaefligerThurston.WeightedCE
