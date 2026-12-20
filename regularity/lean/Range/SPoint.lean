import Range.SPointBase
import Mathlib.Tactic.FieldSimp

/-! Face omissions and the mesh estimate for barycentric grid readings. -/
noncomputable section
namespace HTRange.S
open FiniteTransport

variable {p B : ℕ}

private theorem cube_low (v : Fin p → Set.Icc (0 : ℝ) 1) (i : Fin p)
    (hi : (v i).val = 0) : (cubePoint v).val (Fin.last p) = 0 := by
  induction p with
  | zero => exact Fin.elim0 i
  | succ p ih =>
    rw [cubePoint]
    change (headPoint (v 0) (cubePoint (Fin.tail v))).val (Fin.last p).succ = 0
    rw [headPoint_succ]
    cases i using Fin.cases with
    | zero => rw [hi, zero_mul]
    | succ i => rw [ih (Fin.tail v) i hi, mul_zero]

private theorem cube_high (v : Fin p → Set.Icc (0 : ℝ) 1) (i : Fin p)
    (hi : (v i).val = 1) : (cubePoint v).val i.castSucc = 0 := by
  induction p with
  | zero => exact Fin.elim0 i
  | succ p ih =>
    rw [cubePoint]
    cases i using Fin.cases with
    | zero =>
      change (headPoint (v 0) (cubePoint (Fin.tail v))).val 0 = 0
      rw [headPoint_zero, hi, sub_self]
    | succ i =>
      change (headPoint (v 0) (cubePoint (Fin.tail v))).val i.castSucc.succ = 0
      rw [headPoint_succ, ih (Fin.tail v) i hi, mul_zero]

theorem digit_eq (hB : 2 ≤ B) {a : Addr p} (ha : Legal B a) (i : Fin p) :
    (digit B a i).val = (a.2 i : ℝ) / (B : ℝ)^a.1 := by
  have hb : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  apply min_eq_right
  apply (div_le_one (pow_pos hb _)).mpr
  exact_mod_cast ha i

/-- The two sides omit the last and the corresponding indexed color. -/
theorem point_side (hB : 2 ≤ B) (i : Fin p) (e : ℕ) (he : e ≤ 1) :
    ∃ c : Fin (p+1), ∀ a : Addr p, Legal B a →
      a.2 i = e * B^a.1 → (point B a).val c = 0 := by
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · refine ⟨Fin.last p, ?_⟩
    intro a ha h
    apply cube_low (digit B a) i
    rw [digit_eq hB ha, h, zero_mul, Nat.cast_zero, zero_div]
  · refine ⟨i.castSucc, ?_⟩
    intro a ha h
    apply cube_high (digit B a) i
    have hb : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
    rw [digit_eq hB ha, h, one_mul, Nat.cast_pow, div_self (pow_ne_zero _ hb.ne')]

private theorem unit_prod_diff {a b c d : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a*b-c*d| ≤ |a-c| + |b-d| := by
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb)
    (mul_le_of_le_one_left (abs_nonneg _) hc)

private theorem cube_coord {u v : Fin p → Set.Icc (0 : ℝ) 1} {δ : ℝ}
    (hd : 0 ≤ δ) (h : ∀ i, |(u i).val - (v i).val| ≤ δ) (j : Fin (p+1)) :
    |(cubePoint u).val j - (cubePoint v).val j| ≤ ((p : ℝ)+1)*δ := by
  induction p with
  | zero =>
    rw [cubePoint, cubePoint, sub_self, abs_zero]
    positivity
  | succ p ih =>
    rw [cubePoint, cubePoint, Nat.cast_succ]
    cases j using Fin.cases with
    | zero =>
      rw [headPoint_zero, headPoint_zero, sub_sub_sub_cancel_left, abs_sub_comm]
      exact (h 0).trans (le_mul_of_one_le_left hd (by linarith [Nat.cast_nonneg (α := ℝ) p]))
    | succ j =>
      rw [headPoint_succ, headPoint_succ]
      have hu : |(cubePoint (Fin.tail u)).val j| ≤ 1 := by
        rw [abs_of_nonneg ((cubePoint (Fin.tail u)).property.1 j)]
        exact stdSimplex.le_one _ _
      have hv : |(v 0).val| ≤ 1 := by
        rw [abs_of_nonneg (v 0).property.1]
        exact (v 0).property.2
      refine (unit_prod_diff hu hv).trans ?_
      have ht := ih (u := Fin.tail u) (v := Fin.tail v) (fun i => h i.succ) j
      exact (add_le_add (h 0) ht).trans_eq (by ring)

/-- An offset at any time tag contributes its own normalized digits
    multiplied by the reciprocal coarse denominator. -/
theorem digit_join (hB : 2 ≤ B) {a w : Addr p} (ha : Legal B a)
    (hw : Legal B (join B a w)) (i : Fin p) :
    (digit B (join B a w) i).val =
      (digit B a i).val + ((w.2 i : ℝ) / (B : ℝ)^w.1) / (B : ℝ)^a.1 := by
  have hb : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  rw [digit_eq hB hw, digit_eq hB ha]
  simp only [join, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_add]
  field_simp

private theorem digit_offset (hB : 2 ≤ B) {w : Addr p} (h : ∀ i, w.2 i ≤ B) (i : Fin p) :
    (w.2 i : ℝ) / (B : ℝ)^w.1 ∈ Set.Icc (0 : ℝ) (B : ℝ) := by
  have hb : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  exact ⟨by positivity, (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hb)).trans
    (by exact_mod_cast h i)⟩

/-- The estimate is uniform over the tags of the two offsets, so it
    applies to both horizontal and vertical faces of the template. -/
theorem point_diam (hB : 2 ≤ B) {a w w' : Addr p}
    (ha : Legal B a) (hw : Legal B (join B a w)) (hw' : Legal B (join B a w'))
    (hlo : ∀ i, w.2 i ≤ B) (hhi : ∀ i, w'.2 i ≤ B) :
    dist (point B (join B a w)).val (point B (join B a w')).val ≤
      ((p : ℝ)+1)*(B : ℝ)/(B : ℝ)^a.1 := by
  rw [mul_div_assoc]
  apply (dist_pi_le_iff (by positivity : 0 ≤ ((p : ℝ)+1) * ((B : ℝ)/(B : ℝ)^a.1))).mpr
  intro j
  rw [Real.dist_eq]
  refine cube_coord (u := digit B (join B a w)) (v := digit B (join B a w'))
    (by positivity) ?_ j
  intro i
  rw [digit_join hB ha hw, digit_join hB ha hw', add_sub_add_left_eq_sub,
    ← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (B : ℝ)^a.1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := digit_offset hB hlo i
  have h' := digit_offset hB hhi i
  exact abs_le.mpr ⟨by linarith only [h.1,h'.2], by linarith only [h.2,h'.1]⟩

end HTRange.S
