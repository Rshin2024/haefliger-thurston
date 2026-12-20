import Gap.RScalar
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A zero off-diagonal product leaves a divisor pair and one free integer. -/
noncomputable section
namespace Gap.R

private theorem zero_interval {u : ℝ} (hu : 1 ≤ u) :
    ∃ V : Finset ℤ, (∀ z : ℤ, |(z : ℝ)| ≤ u → z ∈ V) ∧ (V.card : ℝ) ≤ 3 * u := by
  let r := ⌊u⌋
  refine ⟨Finset.Icc (-r) r, ?_, ?_⟩
  · intro z hz
    have h : |z| ≤ r := Int.le_floor.mpr (by simpa only [Int.cast_abs] using hz)
    exact Finset.mem_Icc.mpr (abs_le.mp h)
  · have hr : 0 ≤ r := Int.floor_nonneg.mpr (zero_le_one.trans hu)
    have hcard : ((Finset.Icc (-r) r).card : ℝ) = (r : ℝ) + 1 - (-(r : ℝ)) := by
      exact_mod_cast Int.card_Icc_of_le (-r) r (by omega)
    rw [hcard]
    have hr' : (r : ℝ) ≤ u := Int.floor_le u
    linarith

private theorem zero_card {X : ℝ} {D : ℕ} (hX : 10 ≤ X) (hd : 1 ≤ D)
    (hD : (D : ℝ) ≤ X^801) (hb : DivBound X) (S : Finset (Mat ℤ))
    (hg : ∀ Z ∈ S, Z.det = (D : ℤ)^2 ∧ Z.b * Z.c = 0 ∧
      |(Z.b : ℝ)| ≤ X * D ∧ |(Z.c : ℝ)| ≤ X * D) :
    (S.card : ℝ) ≤ X^6 * D := by
  have hx : 1 ≤ X := by linarith
  have hd' : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hd0 : (0 : ℤ) < D := by exact_mod_cast hd
  have hd2 : |(((D : ℤ)^2 : ℤ) : ℝ)| ≤ X^1604 := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (X^801)^2 := pow_le_pow_left₀ (Nat.cast_nonneg D) hD 2
      _ = X^(801*2) := (pow_mul X 801 2).symm
      _ ≤ _ := pow_le_pow_right₀ hx (by decide)
  obtain ⟨T, hT, cT⟩ := hb ((D : ℤ)^2) (pow_ne_zero _ hd0.ne') hd2
  obtain ⟨V, hV, cV⟩ := zero_interval (one_le_mul_of_one_le_of_one_le hx hd')
  let L := T ×ˢ V
  let B : (ℤ × ℤ) × ℤ → Mat ℤ := fun p => ⟨p.1.1, p.2, 0, p.1.2⟩
  let C : (ℤ × ℤ) × ℤ → Mat ℤ := fun p => ⟨p.1.1, 0, p.2, p.1.2⟩
  have sub : S ⊆ L.image B ∪ L.image C := by
    intro Z hZ
    obtain ⟨hdet, hbc, hb', hc'⟩ := hg Z hZ
    rw [Mat.det, hbc, sub_zero] at hdet
    have had := hT Z.a Z.d hdet
    rcases mul_eq_zero.mp hbc with h | h
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨((Z.a, Z.d), Z.c), Finset.mem_product.mpr
        ⟨had, hV _ hc'⟩, ?_⟩
      ext <;> simp [C, h]
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨((Z.a, Z.d), Z.b), Finset.mem_product.mpr
        ⟨had, hV _ hb'⟩, ?_⟩
      ext <;> simp [B, h]
  have c : S.card ≤ L.card + L.card :=
    (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  simp only [L, Finset.card_product] at c
  have h6 : (6 : ℝ) ≤ X^2 := by
    have h12 := pow_le_pow_right₀ hx (by decide : 1 ≤ 2)
    rw [pow_one] at h12
    linarith
  calc
    _ ≤ (T.card : ℝ) * V.card + (T.card : ℝ) * V.card := by exact_mod_cast c
    _ = 2 * ((T.card : ℝ) * V.card) := (two_mul _).symm
    _ ≤ 2 * (X^3 * (3 * (X * D))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul cT cV (Nat.cast_nonneg _) (by positivity)) (by norm_num)
    _ = 6 * (X^4 * D) := by ring
    _ ≤ X^2 * (X^4 * D) := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = X^6 * D := by ring

/-- Count both triangular cases together, using the scalar bound at every matrix. -/
theorem zero_sum {X N : ℝ} {D : ℕ} (hX : 10 ≤ X) (hd : 1 ≤ D)
    (hD : (D : ℝ) ≤ X^801) (hb : DivBound X) (hs : Scalar X N) (S : Finset (Mat ℤ))
    (hg : ∀ Z ∈ S, Good X D Z ∧ Z.b * Z.c = 0) :
    ∑ Z ∈ S, |trc N (Z.normalize D)| ≤ X^409 * D := by
  have hcard := zero_card hX hd hD hb S (fun Z hZ => by
    obtain ⟨h, hbc⟩ := hg Z hZ
    have he := h.entries hd
    exact ⟨h.1, hbc, he.2.1, he.2.2.1⟩)
  calc
    _ ≤ ∑ _Z ∈ S, X^403 :=
      Finset.sum_le_sum fun Z hZ => (hg Z hZ).1.trivial hd hs
    _ = (S.card : ℝ) * X^403 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ X^6 * D * X^403 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = X^409 * D := by rw [mul_right_comm, ← pow_add]

end Gap.R
