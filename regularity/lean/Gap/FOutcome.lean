import Gap.FReduce
import Gap.FWord
import Gap.FProb
import Gap.FCount

/-! # Exponent layers and the probability of each reduced integral outcome -/
noncomputable section
namespace Gap

variable {I : Type} [Fintype I] [Nonempty I] {p j : ℕ} {M : I → Mat ℤ} {δ c X : ℝ}

/-- For the average of the even alternating words, group equal outcomes
by their primitive numerator and remaining denominator exponent. -/
theorem word_data (h : Letters p M δ) (hd : δ ≤ 1/10) (hc : 0 < c)
    (hc' : c ≤ 1) (hk : c * p ≤ (Fintype.card I : ℝ))
    (h4 : (4:ℝ)^j ≤ X) (hkX : (4/c^2)^j ≤ X) : Nonempty (WordData p j M X) := by
  have pick (l : Fin (2*j) → I) := F.reduce h.prime (F.word_det h (2*j) true l)
  choose v Z hv hZ hw hn he using pick
  refine ⟨⟨v,Z,hv,hZ,he,?_,?_⟩⟩
  · intro l
    rw [← he l]
    obtain ⟨ha,hb,hc₁,hd₁⟩ := F.word_bound h hd j l
    exact ⟨ha.trans h4, hb.trans h4, hc₁.trans h4, hd₁.trans h4⟩
  intro u Y
  let V := Finset.univ.filter fun l => v l = u ∧ Z l = Y
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rcases V.eq_empty_or_nonempty with hzero | ⟨l,hl⟩
  · have hX : 0 ≤ X := (by positivity : 0 ≤ (4:ℝ)^j).trans h4
    dsimp only [V] at hzero
    rw [hzero, Finset.card_empty, Nat.cast_zero, zero_div]
    exact div_nonneg hX (by positivity)

  obtain ⟨hu,hY⟩ := (Finset.mem_filter.mp hl).2
  have hsame : V ⊆ Finset.univ.filter fun l' =>
      word M (2*j) true l' = word M (2*j) true l := by
    intro l' hl'
    obtain ⟨hu',hY'⟩ := (Finset.mem_filter.mp hl').2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [hw l',hw l,hu,hu',hY,hY']
  subst u
  exact F.prob h.prime.pos (hv l) hc hc' hk hkX
    ((Finset.card_le_card hsame).trans (F.word_count h hd _ _ _ _ (hn l)))

#print axioms word_data

end Gap
