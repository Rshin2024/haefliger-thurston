import AnyLimitInterpolation

/-!
# Height estimates and the single distinguished order

The leading 1 in height costs at most a factor two in the exponential
stage price. The two additional powers left over on squaring cover
this price and all fixed constants.
-/

noncomputable section
namespace HaefligerThurston.Dimension

variable {dim : ℕ}

open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Tame HaefligerThurston.RowRate
open HaefligerThurston.Post MeasureTheory Metric Filter
open HaefligerThurston

variable {μ : Measure (HaefligerThurston.DimSpace dim)} {m : ℕ} {g : (HaefligerThurston.DimGroup dim)} {n i k p B : ℕ} {C s t : ℝ}


lemma increase {V : (HaefligerThurston.DimGroup dim) → Prop} {w : Word (HaefligerThurston.DimGroup dim)} {Y : ℝ} (hy : 1 ≤ Y)
    (hs : 0 < s) (hu : s ≤ 1) (hc : 1 ≤ C)
    (hv : RowIn V w)
    (h : ∀ g, V g → sob μ n g ≤ C^(i+1) * s⁻¹^p * Y) :
    RowRate.height μ n w ≤ (2*C)^(i+1) * s⁻¹^p * Y := by
  have h1 : 1 ≤ C^(i+1) * s⁻¹^p * Y :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (one_le_pow₀ ((one_le_inv₀ hs).mpr hu))) hy
  apply (height_of_sob μ (zero_le_one.trans h1)
    (fun _ he => ⟨h _ (hv _ he).1, h _ (hv _ he).2⟩)).trans
  rw [mul_pow,mul_assoc (2^(i+1):ℝ),mul_assoc (2^(i+1):ℝ)]
  apply (add_le_add h1 le_rfl).trans
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : i+1 ≠ 0)) (zero_le_one.trans h1)

lemma square_cost {Y : ℝ} (hs : 0 < s) (hu : s ≤ 1)
    (hc : 1 ≤ C) (h : s*C^(i+1) ≤ 1) (e : Y ≤ s⁻¹^(p+3)) :
    C^(i+1) * s⁻¹^p * Y ≤ (s^2)⁻¹^(p+3) := by
  have hp := zero_lt_one.trans_le hc
  apply (mul_le_mul_of_nonneg_left e (show 0 ≤ C^(i+1) * s⁻¹^p by positivity)).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_le_inv hs h) (show 0 ≤ s⁻¹^p by positivity))
    (show 0 ≤ s⁻¹^(p+3) by positivity)).trans
  rw [← pow_succ',← pow_add,← inv_pow,← pow_mul]
  exact pow_le_pow_right₀ ((one_le_inv₀ hs).mpr hu) (by omega)

lemma auxiliary_cost {Y : ℝ} (hs : 0 < s) (h : C^(i+1) ≤ s⁻¹) (hc : 1 ≤ C)
    (e : Y ≤ s⁻¹^(p+3)) :
    C^(i+1) * s⁻¹^p * Y ≤ s⁻¹^(p+1+(p+3)) := by
  have hp := zero_lt_one.trans_le hc
  apply (mul_le_mul_of_nonneg_left e (show 0 ≤ C^(i+1) * s⁻¹^p by positivity)).trans
  rw [pow_add s⁻¹ (p+1) (p+3),pow_succ' _ p]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)

namespace Program
variable (P : Program μ m) {u : ℕ → ℝ} {R : ℕ} {z : Row} {l : Word (HaefligerThurston.DimGroup dim)}

def Good (u : ℕ → ℝ) (R : ℕ) (z : Row) (l : Word (HaefligerThurston.DimGroup dim)) :=
  l.length = Rows.length P.B m z.2 ∧ val l = 1 ∧
    RowIn (Principal z.2 (sigma u z)) l ∧
    RowRate.height μ R l ≤ (sigma u z)⁻¹^(P.P+3)

structure Ready (u : ℕ → ℝ) (R : ℕ) : Prop where
  seed : Seed u
  large : P.floor ≤ R
  size : ∀ z, sigma u z * P.D^(z.2+1) ≤ 1
  cost : ∀ z, sigma u z * (2*P.price R)^(z.2+1) ≤ 1
  cutoff : ∀ z, sigma u z ≤ P.cutoff R
  input : ∀ z g, Principal z.2 (sigma u z) g → sob μ R g ≤ (sigma u z)⁻¹^(P.P+3) →
    Input z.2 (sigma u z) P.L g

variable {P}

lemma Ready.inputs (h : P.Ready u R) (hl : P.Good u R z l) :
    RowIn (Input z.2 (sigma u z) P.L) l := by
  intro e he
  have a := hl.2.2.1 e he
  have b := row_sob μ R l e he
  exact ⟨h.input z e.1 a.1 (b.1.trans hl.2.2.2),
    h.input z e.2 a.2 (b.2.trans hl.2.2.2)⟩

lemma double_price (P : Program μ m) (n : ℕ) : 1 ≤ 2*P.price n := by
  linarith [(P.rates n).1]

lemma Ready.advance_height (h : P.Ready u R) (hl : P.Good u R z l)
    {V : (HaefligerThurston.DimGroup dim) → Prop} {w : Word (HaefligerThurston.DimGroup dim)} (hw : RowIn V w)
    (e : ∀ g, V g → sob μ R g ≤ P.price R^(z.2+1) * (sigma u z)⁻¹^P.P *
      RowRate.height μ R l) :
    RowRate.height μ R w ≤ (sigma u (z.1,z.2+1))⁻¹^(P.P+3) := by
  rw [sigma_succ,Prod.mk.eta]
  exact (increase (one_le_height ..) (h.seed.positive z) (h.seed.le_one z)
    (P.rates R).1 hw e).trans
      (square_cost (h.seed.positive z) (h.seed.le_one z) (P.double_price R) (h.cost z) hl.2.2.2)

end Program
end HaefligerThurston.Dimension
