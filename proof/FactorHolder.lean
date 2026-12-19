import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Discarded products in the top derivative calculation

On a common support of finite measure, normalize its restricted measure
to mass at most one. The interpolation estimates are inputs, expressed
by majorants for the squared factors. We check the derivative count,
all Hölder exponents, and that the resulting cost is linear in the high
norm, even when the sum of interpolation exponents is strictly below one.
-/

noncomputable section
namespace HaefligerThurston.Factor
open MeasureTheory
open scoped ENNReal

variable {I : Type*} [Fintype I]

lemma lower_count (r : ℕ) (d : I → ℕ)
    (hlo : ∀ i, 2 ≤ d i) (hhi : ∀ i, d i ≤ r-1)
    (hs : ∑ i, (d i - 1) ≤ r-1) :
    ∑ i, (d i - 2) ≤ r-3 := by
  by_cases hc : Fintype.card I ≤ 1
  · have h := Finset.sum_le_card_nsmul Finset.univ (fun i => d i - 2) (r-3)
      (fun i _ => by have := hhi i; omega)
    simp only [Finset.card_univ, smul_eq_mul] at h
    exact h.trans (mul_le_of_le_one_left (Nat.zero_le _) hc)
  · have he : ∑ i, (d i - 1) = (∑ i, (d i - 2)) + Fintype.card I := by
      calc
        _ = ∑ i, (d i - 2 + 1) := Finset.sum_congr rfl fun i _ => by have := hlo i; omega
        _ = _ := by simp [Finset.sum_add_distrib]
    omega

def exponent (r d : ℕ) := ((d-2 : ℕ) : ℝ) / ((r-3 : ℕ) : ℝ)

lemma exponent_budget {r : ℕ} (hr : 3 < r) (d : I → ℕ)
    (hlo : ∀ i, 2 ≤ d i) (hhi : ∀ i, d i ≤ r-1)
    (hs : ∑ i, (d i - 1) ≤ r-1) :
    ∑ i, exponent r (d i) ≤ 1 := by
  have hp : 0 < ((r-3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r-3 by omega)
  unfold exponent
  rw [← Finset.sum_div, div_le_iff₀ hp, one_mul]
  exact_mod_cast lower_count r d hlo hhi hs

lemma prod_rpow_sum {θ : I → ℝ} (hp : ∀ i, 0 ≤ θ i) (A : ℝ≥0∞) :
    ∏ i, A ^ θ i = A ^ (∑ i, θ i) := by
  classical
  suffices ∀ s : Finset I, ∏ i ∈ s, A ^ θ i = A ^ (∑ i ∈ s, θ i) from this _
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih,
      ENNReal.rpow_add_of_nonneg _ _ (hp i) (Finset.sum_nonneg (fun j _ => hp j))]

theorem holder_tame [Nonempty I] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (hm : μ Set.univ ≤ 1) {θ : I → ℝ} (hθ : ∀ i, 0 ≤ θ i) (hs : ∑ i, θ i ≤ 1)
    (u g : I → X → ℝ≥0∞) (C : I → ℝ≥0∞) {B H : ℝ≥0∞}
    (hb : B ≤ 1) (hh : B ≤ H) (hg : ∀ i, AEMeasurable (g i) μ)
    (hG : ∀ i, (∫⁻ x, g i x ∂μ) ≤ H)
    (hinterp : ∀ i x, u i x ^ 2 ≤ C i * B ^ (1-θ i) * g i x ^ θ i) :
    (∫⁻ x, (∏ i, u i x)^2 ∂μ) ≤ (∏ i, C i) * H := by
  let t := ∑ i, θ i
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => hθ i
  have hq : 0 ≤ 1-t := sub_nonneg.mpr hs
  have he : ∀ i, 0 ≤ 1-θ i := fun i => sub_nonneg.mpr
    ((Finset.single_le_sum (f := θ) (fun j _ => hθ j) (Finset.mem_univ i)).trans hs)
  have hmeas : AEMeasurable (fun x => ∏ i, g i x ^ θ i) μ :=
    Finset.univ.aemeasurable_fun_prod fun i _ => (hg i).pow_const _
  have hv : (∫⁻ x, ∏ i, g i x ^ θ i ∂μ) ≤ H ^ t := by
    have h := ENNReal.lintegral_mul_prod_norm_pow_le Finset.univ
      (g := fun _ => 1) aemeasurable_const (fun i _ => hg i) (1-t)
      (p := θ) (sub_add_cancel ..) hq (fun i _ => hθ i)
    simp only [ENNReal.one_rpow, one_mul, lintegral_const] at h
    apply h.trans
    apply le_trans (mul_le_of_le_one_left zero_le (ENNReal.rpow_le_one hm hq))
    exact (Finset.prod_le_prod' (fun i _ => ENNReal.rpow_le_rpow (hG i) (hθ i))).trans_eq
      (prod_rpow_sum hθ H)
  have hw : (∏ i, B ^ (1-θ i)) ≤ H ^ (1-t) := by
    rw [prod_rpow_sum he, Finset.sum_sub_distrib]
    apply le_trans _ (ENNReal.rpow_le_rpow hh hq)
    apply ENNReal.rpow_le_rpow_of_exponent_ge hb
    have hcard : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact sub_le_sub hcard le_rfl
  calc
    _ ≤ ∫⁻ x, ((∏ i, C i) * (∏ i, B ^ (1-θ i))) * (∏ i, g i x ^ θ i) ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod' fun i _ => hinterp i x
    _ ≤ (∏ i, C i) * H ^ (1-t) * H ^ t := by
      rw [lintegral_const_mul'' _ hmeas]
      exact mul_le_mul' (mul_le_mul' le_rfl hw) hv
    _ = _ := by rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ hq ht,
      sub_add_cancel, ENNReal.rpow_one]

theorem lower_product [Nonempty I] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (hm : μ Set.univ ≤ 1) {r : ℕ} (hr : 3 < r) (d : I → ℕ)
    (hlo : ∀ i, 2 ≤ d i) (hhi : ∀ i, d i ≤ r-1)
    (hs : ∑ i, (d i - 1) ≤ r-1)
    (u g : I → X → ℝ≥0∞) (C : I → ℝ≥0∞) {B H : ℝ≥0∞}
    (hb : B ≤ 1) (hh : B ≤ H) (hg : ∀ i, AEMeasurable (g i) μ)
    (hG : ∀ i, (∫⁻ x, g i x ∂μ) ≤ H)
    (hinterp : ∀ i x, u i x ^ 2 ≤ C i * B ^ (1-exponent r (d i)) *
        g i x ^ exponent r (d i)) :
    (∫⁻ x, (∏ i, u i x)^2 ∂μ) ≤ (∏ i, C i) * H :=
  holder_tame hm (fun _ => by unfold exponent; positivity) (exponent_budget hr d hlo hhi hs)
    u g C hb hh hg hG hinterp

end HaefligerThurston.Factor
