import Gap.RBase

/-! A near-parabolic trace is confined to two short integer intervals. -/
noncomputable section
namespace Gap.R

private theorem near_two (t : ℝ) : abs (|t| - 2) ≤ |t ^ 2 - 4| := by
  have he : 1 ≤ |t| + 2 := by linarith [abs_nonneg t]
  calc
    _ ≤ abs (|t| - 2) * (|t| + 2) := le_mul_of_one_le_right (abs_nonneg _) he
    _ = |(|t| - 2) * (|t| + 2)| := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ |t| + 2 by positivity)]
    _ = _ := by rw [show (|t| - 2) * (|t| + 2) = |t| ^ 2 - 4 by ring, sq_abs]

private theorem trace_radius {X : ℝ} {D : ℕ} {Z : Mat ℤ}
    (hd : 1 ≤ D) (h : Good X D Z) :
    ((abs (|Z.tr| - 2 * (D : ℤ)) : ℤ) : ℝ) ≤ (D : ℝ) / X ^ 240 := by
  have hD : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have tr : (Z.normalize D).tr = (Z.tr : ℝ) / D := by
    simp [Mat.normalize, Mat.tr, add_div]
  have near := (near_two (Z.normalize D).tr).trans h.2.2.le
  have he : |(Z.tr : ℝ)| - 2 * (D : ℝ) = (|(Z.normalize D).tr| - 2) * D := by
    rw [tr, abs_div, abs_of_pos hD, sub_mul, div_mul_cancel₀ _ hD.ne']
  push_cast
  rw [he, abs_mul, abs_of_pos hD]
  exact (mul_le_mul_of_nonneg_right near hD.le).trans_eq (by ring)

/-- Every good trace lies within the indicated integer radius of either
twice the denominator or its negative. The union estimate includes the
case where the radius rounds down to zero. -/
theorem trace_set {X : ℝ} {D : ℕ} (hX : 10 ≤ X) (hd : 1 ≤ D) :
    ∃ T : Finset ℤ, (∀ Z : Mat ℤ, Good X D Z → Z.tr ∈ T) ∧
      (T.card : ℝ) ≤ X * (1 + (D : ℝ) / X ^ 240) := by
  let q : ℝ := (D : ℝ) / X ^ 240
  let a : ℤ := ⌊q⌋
  let S := Finset.Icc (2 * (D : ℤ) - a) (2 * (D : ℤ) + a)
  have hq : 0 ≤ q := by unfold q; positivity
  have ha : 0 ≤ a := Int.floor_nonneg.mpr hq
  refine ⟨S ∪ S.image Neg.neg, ?_, ?_⟩
  · intro Z h
    have hrad : abs (|Z.tr| - 2 * (D : ℤ)) ≤ a := Int.le_floor.mpr (trace_radius hd h)
    obtain ⟨hl, hr⟩ := abs_le.mp hrad
    have hm : |Z.tr| ∈ S := Finset.mem_Icc.mpr (by omega)
    apply Finset.mem_union.mpr
    rcases le_total 0 Z.tr with hp | hn
    · exact Or.inl (by rwa [abs_of_nonneg hp] at hm)
    · exact Or.inr (Finset.mem_image.mpr ⟨|Z.tr|, hm, by simp [abs_of_nonpos hn]⟩)
  · have hS : (S.card : ℤ) = 2 * a + 1 := by
      unfold S
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
      ring
    have hS' : (S.card : ℝ) = 2 * (a : ℝ) + 1 := by exact_mod_cast hS
    have hT : (S ∪ S.image Neg.neg).card ≤ S.card + S.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl Finset.card_image_le)
    have hT' : ((S ∪ S.image Neg.neg).card : ℝ) ≤ (S.card : ℝ) + S.card := by
      exact_mod_cast hT
    have hfloor : (a : ℝ) ≤ q := Int.floor_le _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hX (show 0 ≤ 1 + q by positivity))
    linarith only [hS', hT', hfloor, hq]

end Gap.R
