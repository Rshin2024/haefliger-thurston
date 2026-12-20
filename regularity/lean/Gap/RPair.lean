import Gap.RScalar

/-! Counting matrices with a given trace and absolute diagonal difference. -/
namespace Gap.R

private theorem bc_fixed {Z Y : Mat ℤ} (hd : Z.det = Y.det)
    (ht : Z.tr = Y.tr) (hl : (Z.a-Z.d).natAbs = (Y.a-Y.d).natAbs) :
    Z.b * Z.c = Y.b * Y.c := by
  have hs : (Z.a-Z.d)^2 = (Y.a-Y.d)^2 := by
    rcases Int.natAbs_eq_natAbs_iff.mp hl with h | h
    · rw [h]
    · rw [h, neg_sq]
  have ht' : (Z.a+Z.d)^2 = (Y.a+Y.d)^2 := congrArg (fun z : ℤ => z^2) ht
  unfold Mat.det at hd
  linarith only [hs, ht', hd]

private theorem pair_count (t : ℤ) (l : ℕ) (S : Finset (Mat ℤ)) (T : Finset (ℤ × ℤ))
    (hg : ∀ Z ∈ S, (Z.b, Z.c) ∈ T ∧ Z.tr = t ∧ (Z.a-Z.d).natAbs = l) :
    S.card ≤ T.card * 2 := by
  let U : Finset ℤ := {(l : ℤ), -(l : ℤ)}
  have hu : U.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have h : S.card ≤ (T ×ˢ U).card := by
    apply Finset.card_le_card_of_injOn (fun Z : Mat ℤ => ((Z.b, Z.c), Z.a-Z.d))
    · intro Z hZ
      obtain ⟨hm, _, hl⟩ := hg Z hZ
      refine Finset.mem_product.mpr ⟨hm, ?_⟩
      simpa only [U, Finset.mem_insert, Finset.mem_singleton, hl] using
        Int.natAbs_eq (Z.a-Z.d)
    · intro Z hZ Y hY h
      obtain ⟨⟨hb,hc⟩, he⟩ := Prod.mk.inj h |>.imp_left Prod.mk.inj
      have ht := (hg Z hZ).2.1.trans (hg Y hY).2.1.symm
      unfold Mat.tr at ht
      exact Mat.ext (by omega) hb hc (by omega)
  rw [Finset.card_product] at h
  exact h.trans (Nat.mul_le_mul_left _ hu)

/-- The determinant and the two diagonal statistics fix the nonzero
product of the off-diagonal entries. The only extra choice is the sign
of the diagonal difference. -/
theorem pair_card {X : ℝ} {D : ℕ} (hX : 10 ≤ X) (hd : 1 ≤ D) (hD : (D : ℝ) ≤ X^801)
    (hb : DivBound X) (t : ℤ) (l : ℕ) (S : Finset (Mat ℤ))
    (hg : ∀ Z ∈ S, Good X D Z ∧ Z.b * Z.c ≠ 0 ∧ Z.tr = t ∧ (Z.a-Z.d).natAbs = l) :
    (S.card : ℝ) ≤ X^4 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨Y, hY⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hy, hbc, htr, hgap⟩ := hg Y hY
  obtain ⟨T, hT, hcard⟩ := hb _ hbc (hy.bc hd hX hD)
  have hS : S.card ≤ T.card * 2 := by
    apply pair_count t l
    intro Z hZ
    obtain ⟨hz, _, ht, hl⟩ := hg Z hZ
    refine ⟨hT _ _ ?_, ht, hl⟩
    exact bc_fixed (hz.1.trans hy.1.symm) (ht.trans htr.symm) (hl.trans hgap.symm)
  calc
    (S.card : ℝ) ≤ T.card * (2 : ℝ) := by exact_mod_cast hS
    _ ≤ X^3 * X := mul_le_mul hcard (by linarith only [hX]) (by norm_num) (by positivity)
    _ = X^4 := (pow_succ X 3).symm

end Gap.R
