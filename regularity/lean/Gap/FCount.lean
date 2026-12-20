import Gap.FStep
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.Tuple.Basic

/-! Multiplicity of an alternating product at a prescribed common divisor. -/
noncomputable section
namespace Gap.F
open Finset

variable {I : Type} [Fintype I] {p : ℕ} {M : I → Mat ℤ} {δ : ℝ}

private def heads (M : I → Mat ℤ) (k : ℕ) (s : Bool) (X : Mat ℤ) (i : I) :=
  univ.filter fun l : Fin k → I => letter M s i * word M k (!s) l = X

private theorem word_head_sum (M : I → Mat ℤ) (k : ℕ) (s : Bool) (X : Mat ℤ) :
    (univ.filter fun l : Fin (k+1) → I => word M (k+1) s l = X).card =
      ∑ i, (heads M k s X i).card := by
  rw [Finset.card_filter, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => I))
    (fun l => if word M (k+1) s l = X then 1 else 0), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [heads, Finset.card_filter]
  simp only [Fin.consEquiv_apply, word, Fin.cons_zero, Fin.cons_succ, letter]
  rfl

omit [Fintype I] in
private lemma predecessor {b : ℕ} {s : Bool} {i : I} {X Y : Mat ℤ}
    (hn : ¬ Div ((p : ℤ)^b) X) (he : letter M s i * Y = X) :
    ¬ Div ((p : ℤ)^b) Y := by
  rintro ⟨Z, rfl⟩
  exact hn ⟨letter M s i * Z, by rw [← he, Mat.mul_scale]⟩

private theorem exceptional [Nonempty I] (h : Letters p M δ) (hd : δ ≤ 1/10)
    (s : Bool) {X : Mat ℤ} {b : ℕ} (hn : ¬ Div ((p : ℤ)^(b+1)) X) :
    ∃ i₀ : I, ∀ (i : I) (Y : Mat ℤ), letter M s i * Y = X → i ≠ i₀ →
      ¬ Div ((p : ℤ)^b) Y := by
  by_cases hex : ∃ (i : I) (Y : Mat ℤ), letter M s i * Y = X ∧ Div ((p : ℤ)^b) Y
  · obtain ⟨i₀,Y₀,e₀,h₀⟩ := hex
    exact ⟨i₀,fun _ _ e hi hy => hi (one_index h hd s hn hy h₀ e e₀)⟩
  · exact ⟨Classical.arbitrary I,fun i Y e _ hy => hex ⟨i,Y,e,hy⟩⟩

private lemma otherCost (k q b : ℕ) : 2^k * q^b +
    q * (if b = 0 then 0 else 2^k * q^(b-1)) ≤ 2^(k+1) * q^b := by
  cases b with
  | zero => simp [pow_succ]
  | succ b =>
    simp [pow_succ]
    exact le_of_eq (by ring)

/-- At most one letter can keep the full exponent budget. Every other first letter
uses one unit, and a prescribed first letter has a unique predecessor matrix. -/
theorem word_count [Nonempty I] (h : Letters p M δ) (hd : δ ≤ 1/10)
    (k : ℕ) (s : Bool) (X : Mat ℤ) (b : ℕ) (hn : ¬ Div ((p : ℤ)^(b+1)) X) :
    (univ.filter fun l : Fin k → I => word M k s l = X).card ≤
      2^k * Fintype.card I ^ b := by
  classical
  induction k generalizing s X b with
  | zero =>
    apply (Finset.card_filter_le _ _).trans
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, pow_zero, one_mul]
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ Fintype.card_pos.ne')
  | succ k ih =>
    obtain ⟨i₀,hi₀⟩ := exceptional h hd s hn
    let A := 2^k * Fintype.card I ^ b
    let C := if b = 0 then 0 else 2^k * Fintype.card I ^ (b-1)
    rw [word_head_sum]
    calc
      _ ≤ ∑ i : I, ((if i = i₀ then A else 0) + C) := by
        refine Finset.sum_le_sum ?_
        intro i _
        rcases (heads M k s X i).eq_empty_or_nonempty with he | ⟨l,hl⟩
        · rw [he, card_empty]
          exact Nat.zero_le _
        have he : letter M s i * word M k (!s) l = X := (mem_filter.mp hl).2
        have sub : heads M k s X i ⊆
            univ.filter (fun z : Fin k → I => word M k (!s) z = word M k (!s) l) := by
          intro z hz
          exact mem_filter.mpr ⟨mem_univ _, one_prev h s i
            ((mem_filter.mp hz).2.trans he.symm)⟩
        apply (card_le_card sub).trans
        by_cases e : i = i₀
        · rw [ite_eq_left e]
          exact (ih (!s) _ b (predecessor hn he)).trans (Nat.le_add_right _ _)
        · rw [ite_eq_right e, zero_add]
          have hn' := hi₀ i _ he e
          cases b with
          | zero => exact (hn' ⟨_, by rw [pow_zero, Mat.one_scale]⟩).elim
          | succ b =>
            simpa [C] using
              ih (!s) _ b hn'
      _ = A + Fintype.card I * C := by simp [Finset.sum_add_distrib]
      _ ≤ _ := otherCost k (Fintype.card I) b

end Gap.F
