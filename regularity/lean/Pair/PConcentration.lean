import Pair.WBase
import Disproof.PMoment

/-! Simultaneous control on the product of the marked-cell laws. -/
namespace HTPair.P
open Filter

variable {d : Shape}

theorem card_cell (d : Shape) (n : ℕ) : (Fintype.card (Cell d n) : ℝ) = wh n ^ (8*d.n) := by
  simp only [Cell, I, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, wh]
  rw [← pow_mul ((2:ℝ)^n)]

/-- Keep the target deviation fixed while increasing the number of cells.
Only one additional power of x is needed to dominate the test entropy. -/
private theorem fixed_selection {I Ω T : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
    [Nonempty Ω] [Fintype T] (n : ℕ) (x y L d : ℝ) (f : T → (I → Ω) → ℝ)
    (hn : 0 < n) (hx : 1 ≤ x) (hy : 0 < y) (hd : 0 < d)
    (hx₁ : 1 ≤ 2 * d * y) (hx₂ : 4 * d^2 * y^2 * (1+L) < x)
    (hcells : (Fintype.card I : ℝ) = x^(8*n))
    (htests : (Fintype.card T : ℝ) ≤ Real.exp (L*x^(6*n+1)))
    (h : ∀ j a b i, (∀ l, l ≠ i → a l = b l) →
      |f j a - f j b| ≤ d * (x^(8*n))⁻¹) :
    ∃ a, ∀ j, |f j a - avg (f j)| ≤ y⁻¹ := by
  have hpos : 0 < x := zero_lt_one.trans_le hx
  have margin : 1 + L * x ^ (6*n+1) < x^(8*n) / (4*d^2*y^2) := by
    rw [lt_div_iff₀ (by positivity : 0 < 4*d^2*y^2)]
    calc
      _ ≤ ((1+L)*x^(6*n+1)) * (4*d^2*y^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [add_mul, one_mul]
        exact add_le_add (one_le_pow₀ hx) le_rfl
      _ = (4*d^2*y^2*(1+L))*x^(6*n+1) := by
        ring
      _ < x * x^(6*n+1) :=
          mul_lt_mul_of_pos_right hx₂ (by positivity)
      _ = x^(6*n+1+1) := (pow_succ' _ _).symm
      _ ≤ x^(8*n) := pow_le_pow_right₀ hx (by omega)
  let t := x^(8*n) / (2*d^2*y)
  have ht : 0 ≤ t := by unfold t; positivity
  have ed : t * (d * (x^(8*n))⁻¹) = 1 / (2*d*y) := by
    unfold t
    field_simp
  have hsmall : t * (d * (x^(8*n))⁻¹) ≤ 1 := by
    rw [ed, div_le_iff₀ (by positivity : 0 < 2*d*y), one_mul]
    exact hx₁
  have esq : (Fintype.card I : ℝ) * (t * (d * (x^(8*n))⁻¹))^2 =
      x^(8*n) / (4*d^2*y^2) := by
    rw [hcells, ed]
    field_simp
    ring
  have efin : t * y⁻¹ = 2 * (x^(8*n)/(4*d^2*y^2)) := by
    unfold t
    field_simp
    ring
  refine HTNegative.P.simultaneous f _ t y⁻¹ (by positivity) ht hsmall h ?_
  rw [esq, efin]
  have two : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.exp 1 * Real.exp (L*x^(6*n+1)) * Real.exp (x^(8*n)/(4*d^2*y^2)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul two htests (by positivity) (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ < _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_lt_exp.mpr (by linarith only [margin])

/-- For any fixed precision a single assignment works for all tests at once.
The bound is uniform over the choice of finite mark space and test family. -/
theorem wave_concentration (L b ε : ℝ) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (Ω T : Type) [Fintype Ω] [Nonempty Ω] [Fintype T]
        (F : T → (Cell d n → Ω) → ℝ),
      (Fintype.card T : ℝ) ≤ Real.exp (L * wh n ^ (6*d.n+1)) →
      (∀ t a a' i, (∀ j, j ≠ i → a j = a' j) →
        |F t a - F t a'| ≤ b * (wh n ^ (8*d.n))⁻¹) →
      ∃ a, ∀ t, |F t a - avg (F t)| ≤ ε := by
  have hw : Tendsto wh atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  let y := max (1/(2*b)) ε⁻¹
  have hy : 0 < y := lt_of_lt_of_le (inv_pos.mpr he) (le_max_right _ _)
  have ht : 1 ≤ 2*b*y := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < 2*b)).mp (le_max_left _ _)
  have ht' : y⁻¹ ≤ ε := (inv_le_comm₀ hy he).mpr (le_max_right _ _)
  filter_upwards [hw.eventually (eventually_ge_atTop 1),
    hw.eventually (eventually_gt_atTop (4*b^2*y^2*(1+L)))] with n h₁ h₂
  intro Ω T instΩ nonemptyΩ instT F htests hdiff
  obtain ⟨a,ha⟩ := fixed_selection d.n (wh n) y L b F d.hn h₁ hy hb ht h₂
    (card_cell d n) htests hdiff
  exact ⟨a, fun t => (ha t).trans ht'⟩

end HTPair.P
