import FactorLeading
import Mathlib.Analysis.Seminorm

/-!
# Combining the one-step analytic bounds

The index i counts orders above s. G is the homogeneous norm of the
residual, D that of the fragmented expansion, and L controls the lower
norms of both. We never assume contraction of the iteration.
-/

noncomputable section
namespace HaefligerThurston.Factor

structure Scale where
  n : ℕ
  s : ℕ
  C : ℝ
  δ : ℝ
  hc : 0 ≤ C
  hd : 0 < δ
  hd' : δ ≤ 1/6
  small : 8*C*δ ≤ 1
  order : 3 ≤ s
  large : 4*(C + (1+(n:ℝ)/2)/2 + 6) ≤ (s:ℝ)

namespace Scale
variable (a : Scale)

def outer := 1 + a.C*a.δ^2
def expand (i : ℕ) := expansion a.n (a.s+i) a.C a.δ

lemma δ_one : a.δ ≤ 1 := by linarith [a.hd']
lemma outer_one : 1 ≤ a.outer := le_add_of_nonneg_right (mul_nonneg a.hc (sq_nonneg _))
lemma outer_nn : 0 ≤ a.outer := zero_le_one.trans a.outer_one
lemma outer_two : a.outer ≤ 2 := by
  unfold outer
  have h : a.C*a.δ ≤ 1 := by linarith [a.small]
  linarith [mul_le_mul_of_nonneg_right h a.hd.le, a.δ_one]

lemma expand_nn (i : ℕ) : 0 ≤ a.expand i := expansion_nonneg _ _ a.hc a.hd.le

lemma full_gap (i : ℕ) : a.outer * a.expand i * a.outer ≤ 1 - 3*a.δ := by
  have hr : a.s ≤ a.s+i := by omega
  exact (expansion_le _ _ (a.order.trans hr) a.hc a.hd.le).trans
    (leading_gap a.hc a.hd.le a.hd' a.small
      (a.large.trans (by exact_mod_cast hr)))

lemma short_gap (i : ℕ) : a.outer * a.expand i ≤ 1 - 3*a.δ :=
  (le_mul_of_one_le_right (mul_nonneg a.outer_nn (a.expand_nn i))
    a.outer_one).trans (a.full_gap i)

lemma short_one (i : ℕ) : a.outer * a.expand i ≤ 1 :=
  (a.short_gap i).trans (by linarith [a.hd])

end Scale

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A common majorant K may be increased separately at every order. The
local boundedness in the qualitative hypothesis is expressed directly
on bounded sets of the previous seminorm. -/
structure Bounds (a : Scale) (p : ℕ → Seminorm ℝ E) (T : E → E) where
  K : ℕ → ℝ
  Y : ℕ → ℝ
  G : ℕ → E → ℝ
  D : ℕ → E → ℝ
  L : ℕ → E → ℝ
  β : ℝ
  K1 : ∀ i, 1 ≤ K i
  Y0 : ∀ i, 0 ≤ Y i
  L0 : ∀ i h, p 0 h ≤ β → 0 ≤ L i h
  residual : ∀ i h, p 0 h ≤ β → G i h ≤ (1 + K i * a.δ^2) * p i h
  lower : ∀ i h, p 0 h ≤ β → L i h ≤ K i * a.δ^2 * p i h
  fragment : ∀ i h, p 0 h ≤ β → D i h ≤ a.expand i * G i h + K i * L i h
  compose : ∀ i h, p 0 h ≤ β → p i (T h) ≤ a.outer * D i h + K i * (Y i + L i h)
  smooth : ∀ i (M : ℝ), 0 ≤ M → ∃ A : ℝ, 0 ≤ A ∧ ∀ h, p 0 h ≤ β → p i h ≤ M →
    G (i+1) h ≤ a.outer * p (i+1) h + A ∧ L (i+1) h ≤ A

namespace Bounds
variable {a : Scale} {p : ℕ → Seminorm ℝ E} {T : E → E} (b : Bounds a p T)

def eligible (i : ℕ) : Prop := 4 * b.K i ^ 2 * a.δ ≤ 1

lemma K0 (i : ℕ) : 0 ≤ b.K i := zero_le_one.trans (b.K1 i)

lemma combine (i : ℕ) (h : E) (hh : p 0 h ≤ b.β) :
    p i (T h) ≤ a.outer * a.expand i * b.G i h + 3 * b.K i * b.L i h + b.K i * b.Y i := by
  have hd := mul_le_mul_of_nonneg_left (b.fragment i h hh) a.outer_nn
  have hl := mul_le_mul_of_nonneg_right a.outer_two
    (mul_nonneg (b.K0 i) (b.L0 i h hh))
  linarith only [hd, hl, b.compose i h hh]

/-- Quantitative at every eligible order, regardless of eligibility at
the intervening orders. -/
theorem quantitative (i : ℕ) (hi : b.eligible i) (h : E) (hh : p 0 h ≤ b.β) :
    p i (T h) ≤ (1-2*a.δ) * p i h + b.K i * b.Y i := by
  have hp := apply_nonneg (p i) h
  have hk := b.K0 i
  have hs := mul_nonneg a.outer_nn (a.expand_nn i)
  have hd := a.hd
  have h1 := mul_le_mul_of_nonneg_left (b.residual i h hh) hs
  have h2 := mul_le_mul_of_nonneg_right (a.short_one i)
    (show 0 ≤ b.K i * a.δ^2 * p i h by positivity)
  have h3 := mul_le_mul_of_nonneg_right
    (show b.K i ≤ b.K i ^ 2 by nlinarith [b.K1 i])
    (show 0 ≤ a.δ^2 * p i h by positivity)
  have h4 := mul_le_mul_of_nonneg_left (b.lower i h hh)
    (show 0 ≤ 3 * b.K i by positivity)
  have h5 := mul_le_mul_of_nonneg_right (a.short_gap i) hp
  have h6 := mul_le_mul_of_nonneg_right (show 4 * b.K i ^ 2 * a.δ ≤ 1 from hi)
    (show 0 ≤ a.δ * p i h by positivity)
  linarith only [b.combine i h hh, h1, h2, h3, h4, h5, h6]

/-- For each fixed smoothing scale the additive cost can grow arbitrarily
with the order, with Y, and with the preceding bound. -/
theorem qualitative (i : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h, p 0 h ≤ b.β → p i h ≤ M →
      p (i+1) (T h) ≤ (1-a.δ) * p (i+1) h + A := by
  obtain ⟨A, hA, hs⟩ := b.smooth i M hM
  have hk := b.K0 (i+1)
  have hy := b.Y0 (i+1)
  refine ⟨A + 3*b.K (i+1)*A + b.K (i+1)*b.Y (i+1), by positivity, ?_⟩
  intro h hh hp
  obtain ⟨hg, hl⟩ := hs h hh hp
  have h1 := mul_le_mul_of_nonneg_left hg (mul_nonneg a.outer_nn (a.expand_nn (i+1)))
  have h2 := mul_le_mul_of_nonneg_right (a.short_one (i+1)) hA
  have h3 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 3*b.K (i+1) by positivity)
  have h4 := mul_le_mul_of_nonneg_right (a.full_gap (i+1)) (apply_nonneg (p (i+1)) h)
  have h5 := mul_nonneg a.hd.le (apply_nonneg (p (i+1)) h)
  linarith only [b.combine (i+1) h hh, h1, h2, h3, h4, h5]

end Bounds
end HaefligerThurston.Factor
