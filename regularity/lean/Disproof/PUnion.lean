import Disproof.WBase

namespace HTNegative.P

/-- A common outcome follows by averaging the sum of both exponential tails. -/
theorem choose_of_exps {X T : Type} [Fintype X] [Nonempty X] [Fintype T]
    (f : T → X → ℝ) (t ε b : ℝ) (ht : 0 ≤ t)
    (hp : ∀ j, avg (fun x => Real.exp (t * (f j x - avg (f j)))) ≤ Real.exp b)
    (hm : ∀ j, avg (fun x => Real.exp (t * (avg (f j) - f j x))) ≤ Real.exp b)
    (hsmall : 2 * (Fintype.card T : ℝ) * Real.exp b < Real.exp (t*ε)) :
    ∃ x, ∀ j, |f j x - avg (f j)| ≤ ε := by
  classical
  let W : T → X → ℝ := fun j x =>
    Real.exp (t * (f j x - avg (f j))) + Real.exp (t * (avg (f j) - f j x))
  have hw (j : T) (x : X) : 0 ≤ W j x :=
    add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have upper : avg (fun x => ∑ j, W j x) < Real.exp (t * ε) := by
    calc
      _ = ∑ j, avg (W j) := by
        simp only [avg, div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_comm
      _ ≤ ∑ _j : T, (Real.exp b + Real.exp b) := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [W, avg, Finset.sum_add_distrib, add_div] using add_le_add (hp j) (hm j)
      _ = 2 * (Fintype.card T : ℝ) * Real.exp b := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      _ < Real.exp (t * ε) := hsmall
  by_contra he
  have lower (x : X) : Real.exp (t * ε) ≤ ∑ j, W j x := by
    have hn : ¬ ∀ j, |f j x - avg (f j)| ≤ ε := fun hx => he ⟨x, hx⟩
    obtain ⟨j, hj⟩ := not_forall.mp hn
    have h : ε ≤ |f j x - avg (f j)| := (lt_of_not_ge hj).le
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => W i x)
      (fun i _ => hw i x) (Finset.mem_univ j))
    rw [abs_eq_max_neg, neg_sub] at h
    rcases le_max_iff.mp h with h | h
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
  apply (not_le.mpr upper)
  unfold avg
  have hX : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ hX, mul_comm]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun x _ => lower x))

end HTNegative.P
