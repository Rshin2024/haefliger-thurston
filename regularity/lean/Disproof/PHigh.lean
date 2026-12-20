import Disproof.PMoment

/-! An inverse-mesh tolerance for the marked-grid construction in every
spatial dimension at least two. This module has no geometric assumptions. -/
noncomputable section
namespace HTNegative.P
open Filter

theorem high_selection {I Ω T : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
    [Nonempty Ω] [Fintype T] (n : ℕ) (x L d : ℝ) (f : T → (I → Ω) → ℝ)
    (hn : 2 ≤ n) (hx : 1 ≤ x) (hd : 0 < d)
    (hx₁ : 1 ≤ 2 * d * x) (hx₂ : 4 * d^2 * (1+L) < x)
    (hcells : (Fintype.card I : ℝ) = x^(8*n))
    (htests : (Fintype.card T : ℝ) ≤ Real.exp (L*x^(6*n+1)))
    (h : ∀ j a b i, (∀ l, l ≠ i → a l = b l) →
      |f j a - f j b| ≤ d * (x^(8*n))⁻¹) :
    ∃ a, ∀ j, |f j a - avg (f j)| ≤ x⁻¹ := by
  have hpos : 0 < x := zero_lt_one.trans_le hx
  have margin : 1 + L * x ^ (6*n+1) < x^(8*n) / (4*d^2*x^2) := by
    rw [lt_div_iff₀ (by positivity : 0 < 4*d^2*x^2)]
    calc
      _ ≤ ((1+L)*x^(6*n+1)) * (4*d^2*x^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [add_mul, one_mul]
        exact add_le_add (one_le_pow₀ hx) le_rfl
      _ = (4*d^2*(1+L))*x^(6*n+1+2) := by
        rw [pow_add]
        ring
      _ < x * x^(6*n+1+2) :=
          mul_lt_mul_of_pos_right hx₂ (by positivity)
      _ = x^(6*n+1+2+1) := (pow_succ' _ _).symm
      _ ≤ x^(8*n) := pow_le_pow_right₀ hx (by omega)
  let t := x^(8*n) / (2*d^2*x)
  have ht : 0 ≤ t := by unfold t; positivity
  have ed : t * (d * (x^(8*n))⁻¹) = 1 / (2*d*x) := by
    unfold t
    field_simp
  have hsmall : t * (d * (x^(8*n))⁻¹) ≤ 1 := by
    rw [ed, div_le_iff₀ (by positivity : 0 < 2*d*x), one_mul]
    exact hx₁
  have esq : (Fintype.card I : ℝ) * (t * (d * (x^(8*n))⁻¹))^2 =
      x^(8*n) / (4*d^2*x^2) := by
    rw [hcells, ed]
    field_simp
    ring
  have efin : t * x⁻¹ = 2 * (x^(8*n)/(4*d^2*x^2)) := by
    unfold t
    field_simp
    ring
  refine simultaneous f _ t _ (by positivity) ht hsmall h ?_
  rw [esq, efin]
  have two : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.exp 1 * Real.exp (L*x^(6*n+1)) * Real.exp (x^(8*n)/(4*d^2*x^2)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul two htests (by positivity) (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ < _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_lt_exp.mpr (by linarith only [margin])

theorem high_eventually (n : ℕ) (hn : 2 ≤ n) (L d : ℝ) (hd : 0 < d) :
    ∀ᶠ m : ℕ in atTop,
    ∀ (I Ω T : Type) [Fintype I] [DecidableEq I] [Fintype Ω]
      [Nonempty Ω] [Fintype T] (f : T → (I → Ω) → ℝ),
      (Fintype.card I : ℝ) = (m : ℝ)^(8*n) →
      (Fintype.card T : ℝ) ≤ Real.exp (L*(m : ℝ)^(6*n+1)) →
      (∀ j a b i, (∀ l, l ≠ i → a l = b l) →
        |f j a - f j b| ≤ d * ((m : ℝ)^(8*n))⁻¹) →
      ∃ a, ∀ j, |f j a - avg (f j)| ≤ (m : ℝ)⁻¹ := by
  have hm : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hm.eventually (eventually_ge_atTop 1),
    hm.eventually (eventually_ge_atTop (1/(2*d))),
    hm.eventually (eventually_gt_atTop (4*d^2*(1+L)))] with m h1 h2 h3
  intro I Ω T instI decI instΩ nonemptyΩ instT f
  apply high_selection n m L d f hn h1 hd _ h3
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < 2*d)).mp h2

end HTNegative.P
