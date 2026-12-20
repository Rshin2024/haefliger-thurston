import Range.ACollarNat
import Range.ARawRes

/-! Uniform coordinate bounds and agreement for a single address coordinate. -/
noncomputable section
namespace HTRange.A
variable {d B L J m l j x y : ℕ}

namespace Collar
lemma ramp_off (hB : 2 ≤ B) (h : B^j ≤ 4*B*x) : ramp B j x = 0 := by
  have hp : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [ramp, max_eq_left]
  apply sub_nonpos.mpr
  rw [le_div_iff₀ (pow_pos hp _), one_mul]
  exact_mod_cast h

lemma ramp_start (B j : ℕ) : ramp B j 0 = 1 := by simp [ramp]

lemma raw_start (P : Path d B L J) (j : ℕ) : raw P j 0 = 0 := by
  cases j with
  | zero => rfl
  | succ j => simp [raw, digit, phase, P.start]

lemma raw_finish (P : Path d B L J) (hj : j ≤ m) : raw P j (B^m) = 0 := by
  have he : B^m % B^j = 0 % B^j := by
    rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow B hj), Nat.zero_mod]
  exact (raw_eq P he).trans (raw_start P j)

lemma read_start [NeZero d] (P : Path d B L J) (hB : 2 ≤ B) (hj : j ≤ m) :
    (read P m j 0).1 0 = -4 := by
  have h : 4*B*0 < B^j := by rw [mul_zero]; exact pow_pos (by omega) _
  simp only [read, raw_start, Fin.val_zero, ↓reduceIte, ramp_start,
    ramp_off hB (exclusive hB hj h)]
  norm_num

lemma read_finish [NeZero d] (P : Path d B L J) (hB : 2 ≤ B) (hj : j ≤ m) :
    (read P m j (B^m)).1 0 = -8 := by
  have h : 4*B*0 < B^j := by rw [mul_zero]; exact pow_pos (by omega) _
  have he := exclusive hB hj h
  rw [Nat.sub_zero] at he
  simp [read, raw_finish P hj, ramp_off hB he, ramp_start]

end Collar
open Collar

lemma read_shared_bound (P : Path d B L J) (m j x : ℕ) :
    (read P m j x).2 ∈ Set.Icc (0 : ℝ) 2 :=
  (raw_bounds P j x).2

lemma read_shared_eq (P : Path d B L J) (m l : ℕ) (hr : x % B^j = y % B^j) :
    (read P m j x).2 = (read P l j y).2 :=
  by simp only [read, raw_eq P hr]

lemma read_private_bound (P : Path d B L J) (hB : 2 ≤ B) (hj : j ≤ m) (x : ℕ)
    (i : Fin d) : |(read P m j x).1 i| ≤ 10 := by
  obtain ⟨h₀,h₂⟩ := (raw_bounds P j x).1 i
  simp only [read]
  split
  · by_cases hl : 4*B*x < B^j
    · rw [ramp_off hB (exclusive hB hj hl)]
      exact abs_le.mpr (by constructor <;> linarith [ramp_nonneg B j x, ramp_le_one B j x])
    · rw [ramp_off hB (le_of_not_gt hl)]
      exact abs_le.mpr (by constructor <;>
        linarith [ramp_nonneg B j (B^m-x), ramp_le_one B j (B^m-x)])
  · exact abs_le.mpr (by constructor <;> linarith)

lemma read_eq (P : Path d B L J) (hB : 2 ≤ B) (hx : x ≤ B^m) (hy : y ≤ B^l)
    (hj : j ≤ m) (hj' : j ≤ l) (hr : x % B^j = y % B^j)
    (ht : tag B m j x = tag B l j y) : read P m j x = read P l j y := by
  have h₁ := @exclusive B j m x hB hj
  have h₂ := @exclusive B j l y hB hj'
  have low : 4*B*x < B^j ↔ 4*B*y < B^j := by
    unfold tag at ht
    split_ifs at ht <;> omega
  have high : 4*B*(B^m-x) < B^j ↔ 4*B*(B^l-y) < B^j := by
    unfold tag at ht
    split_ifs at ht <;> omega
  have el : ramp B j x = ramp B j y := by
    by_cases h : 4*B*x < B^j
    · rw [low_eq hr (shrink hB h) (shrink hB (low.mp h))]
    · rw [ramp_off hB (not_lt.mp h), ramp_off hB (not_lt.mp (mt low.mpr h))]
  have eu : ramp B j (B^m-x) = ramp B j (B^l-y) := by
    by_cases h : 4*B*(B^m-x) < B^j
    · rw [high_eq hx hy hj hj' hr (shrink hB h) (shrink hB (high.mp h))]
    · rw [ramp_off hB (not_lt.mp h), ramp_off hB (not_lt.mp (mt high.mpr h))]
  simp only [read, raw_eq P hr, el, eu]

lemma read_endpoints [NeZero d] (P : Path d B L J) (hB : 2 ≤ B)
    (hx : x ≤ 1) (hy : y ≤ 1) (hne : x ≠ y) :
    4 ≤ |(read P 0 0 x).1 0 - (read P 0 0 y).1 0| := by
  have hs := read_start P hB (le_refl 0)
  have he := read_finish P hB (le_refl 0)
  rw [pow_zero] at he
  rcases (show x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rw [hs, he] <;> norm_num

end HTRange.A
