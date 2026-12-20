import Gap.Base
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Completing a coprime positive column with controlled normalized entries. -/
namespace Gap.F

private theorem complete_column {p a c : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a c) :
    ∃ b d : ℤ, 0 ≤ b ∧ b < a ∧ (a : ℤ) * d - b * c = p := by
  let z : ℤ := -(p : ℤ) * a.gcdB c
  let b := z % (a : ℤ)
  let d : ℤ := (p : ℤ) * a.gcdA c - (z / (a : ℤ)) * c
  have ha' : 0 < (a : ℤ) := by exact_mod_cast ha
  refine ⟨b, d, Int.emod_nonneg _ ha'.ne', Int.emod_lt_of_pos _ ha', ?_⟩
  calc
    (a : ℤ) * d - b * c =
        (p : ℤ) * ((a : ℤ) * a.gcdA c + (c : ℤ) * a.gcdB c) := by
      unfold b d
      rw [Int.emod_def]
      unfold z
      ring
    _ = _ := by rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one, mul_one]

theorem column {s p a c : ℕ} (hs : 1 ≤ s) (hp : s^2 ≤ p) (hp' : p ≤ 4*s^2)
    (ha : 0 < a) (ha' : s ≤ 8*a) (ha'' : a ≤ s) (hc : 0 < c) (hc' : c ≤ s)
    (hcop : Nat.Coprime a c) :
    ∃ X : Mat ℤ, X.a = a ∧ X.c = c ∧ X.det = p ∧ (X.normalize (Real.sqrt p)).Bound 64 := by
  obtain ⟨b,d,hb,hba,hdet⟩ := complete_column (p := p) ha hcop
  refine ⟨⟨a,b,c,d⟩, rfl, rfl, hdet, ?_⟩
  have hs0 : (0:ℝ) < s := by exact_mod_cast (show 0 < s from hs)
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hb0 : (0:ℝ) ≤ b := by exact_mod_cast hb
  have hbs : (b:ℝ) ≤ s := by
    exact_mod_cast hba.le.trans (Int.ofNat_le.mpr ha'')
  have hcs : (c:ℝ) ≤ s := by exact_mod_cast hc'
  have has : (a:ℝ) ≤ s := by exact_mod_cast ha''
  have hs8 : (s:ℝ) ≤ 8*a := by exact_mod_cast ha'
  have hp4 : (p:ℝ) ≤ 4*(s:ℝ)^2 := by exact_mod_cast hp'
  have hsq : (s:ℝ) ≤ Real.sqrt p :=
    (Real.le_sqrt hs0.le (Nat.cast_nonneg p)).mpr (by exact_mod_cast hp)
  have hr : 0 < Real.sqrt p := hs0.trans_le hsq
  have he : (a:ℝ) * d - (b:ℝ) * c = p := by exact_mod_cast hdet
  have hd0 : (0:ℝ) ≤ d := by
    apply le_of_mul_le_mul_left _ ha0
    linarith only [he, mul_nonneg hb0 hc0.le, Nat.cast_nonneg (α := ℝ) p]
  have hds : (d:ℝ) ≤ 64 * s := by
    apply le_of_mul_le_mul_left _ ha0
    nlinarith only [he, hp4, mul_le_mul hbs hcs hc0.le hs0.le,
      mul_le_mul_of_nonneg_right hs8 hs0.le, mul_pos ha0 hs0]
  have norm_bound {x : ℝ} (hx : 0 ≤ x) (hxs : x ≤ 64 * s) :
      |x / Real.sqrt p| ≤ 64 := by
    rw [abs_of_nonneg (div_nonneg hx hr.le), div_le_iff₀ hr]
    exact hxs.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
  have h64 : (s:ℝ) ≤ 64 * s := by linarith only [hs0]
  simp only [Mat.Bound, Mat.normalize, Int.cast_natCast]
  exact ⟨norm_bound ha0.le (has.trans h64), norm_bound hb0 (hbs.trans h64),
    norm_bound hc0.le (hcs.trans h64), norm_bound hd0 hds⟩

end Gap.F
