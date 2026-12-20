import Gap.FData
import Gap.MBase
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Ring

/-! # A common column nonzero modulo p determines the image line -/
namespace Gap.F

private theorem div_entries {p : ℤ} (X : Mat ℤ)
    (ha : p ∣ X.a) (hb : p ∣ X.b) (hc : p ∣ X.c) (hd : p ∣ X.d) :
    Div p X := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  obtain ⟨d,hd⟩ := hd
  exact ⟨⟨a,b,c,d⟩, Mat.ext ha hb hc hd⟩

/-- Two rows annihilating a common nonzero vector have zero determinant
modulo the prime. Multiply by the two coordinates before canceling. -/
private theorem row_det {p x y a b c d : ℤ} (hp : Prime p)
    (hxy : ¬(p ∣ x ∧ p ∣ y)) (h₁ : p ∣ a*x + b*y) (h₂ : p ∣ c*x + d*y) :
    p ∣ a*d - b*c := by
  have hx : p ∣ x * (a*d - b*c) := by
    rw [show x * (a*d - b*c) = d * (a*x + b*y) - b * (c*x + d*y) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h₁ d) (dvd_mul_of_dvd_right h₂ b)
  have hy : p ∣ y * (a*d - b*c) := by
    rw [show y * (a*d - b*c) = a * (c*x + d*y) - c * (a*x + b*y) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h₂ a) (dvd_mul_of_dvd_right h₁ c)
  by_contra hn
  exact hxy ⟨(hp.dvd_or_dvd hx).resolve_right hn, (hp.dvd_or_dvd hy).resolve_right hn⟩

private theorem common_column {p x y : ℤ} {A B : Mat ℤ} (hp : Prime p)
    (hxy : ¬(p ∣ x ∧ p ∣ y))
    (ha : p ∣ A.adj.a*x + A.adj.b*y) (ha' : p ∣ A.adj.c*x + A.adj.d*y)
    (hb : p ∣ B.d*x + -B.b*y) (hb' : p ∣ -B.c*x + B.a*y) :
    Div p (A.adj * B) := by
  have row {a b : ℤ} (h : p ∣ a*x + b*y) :
      p ∣ a*B.a + b*B.c ∧ p ∣ a*B.b + b*B.d := by
    constructor
    · rw [show a*B.a + b*B.c = a*B.a - b*(-B.c) by ring]
      exact row_det hp hxy h hb'
    · rw [show a*B.b + b*B.d = -(a*(-B.b) - b*B.d) by ring]
      exact dvd_neg.mpr (row_det hp hxy h hb)
  exact div_entries _ (row ha).1 (row ha).2 (row ha').1 (row ha').2

/-- Either nonzero column of the common product suffices. -/
theorem same_line {p : ℕ} (hp : p.Prime) {A B U V : Mat ℤ}
    (ha : A.det = p) (hb : B.det = p) (he : A * U = B * V)
    (hn : ¬ Div (p : ℤ) (A * U)) : Div (p : ℤ) (A.adj * B) := by
  have hA : A.adj * (A * U) = Mat.scale (p : ℤ) U := by
    rw [← mul_assoc, Mat.adj_mul, ha, Mat.scale_mul, one_mul]
  have hB : B.adj * (A * U) = Mat.scale (p : ℤ) V := by
    rw [he, ← mul_assoc, Mat.adj_mul, hb, Mat.scale_mul, one_mul]
  have hp' := Nat.prime_iff_prime_int.mp hp
  by_cases h : (p : ℤ) ∣ (A * U).a ∧ (p : ℤ) ∣ (A * U).c
  · have h' : ¬((p : ℤ) ∣ (A * U).b ∧ (p : ℤ) ∣ (A * U).d) :=
      fun e => hn (div_entries _ h.1 e.1 h.2 e.2)
    exact common_column hp' h'
      ⟨U.b, congrArg Mat.b hA⟩ ⟨U.d, congrArg Mat.d hA⟩
      ⟨V.b, congrArg Mat.b hB⟩ ⟨V.d, congrArg Mat.d hB⟩
  · exact common_column hp' h
      ⟨U.a, congrArg Mat.a hA⟩ ⟨U.c, congrArg Mat.c hA⟩
      ⟨V.a, congrArg Mat.a hB⟩ ⟨V.c, congrArg Mat.c hB⟩

end Gap.F
