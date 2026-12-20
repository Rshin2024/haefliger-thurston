import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Linarith

/-! A common anchor and subsequence for countably many nonnegative column costs. -/

noncomputable section
namespace HTOrbit.V

open Filter MeasureTheory
open scoped ENNReal NNReal

/-- Split a positive budget among a countable family using positive real shares. -/
theorem tiny_budget (J : Type) [Countable J] (a : ℝ≥0∞) (ha : 0 < a) :
    ∃ b : J → ℝ, (∀ j, 0 < b j) ∧ (∑' j, ENNReal.ofReal (b j)) ≤ a := by
  obtain ⟨b, hb, hsum⟩ := ENNReal.exists_pos_sum_of_countable ha.ne' J
  refine ⟨fun j => (b j : ℝ), fun j => NNReal.coe_pos.mpr (hb j), ?_⟩
  simpa only [ENNReal.ofReal_coe_nnreal] using hsum.le

/-- A strict gap between the uniform integral bound and the threshold on S
gives a single point with infinitely many good readings. -/
private theorem anchor_below {X : Type} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : MeasurableSet S) (F : ℕ → X → ℝ≥0∞)
    (hF : ∀ m, Measurable (F m)) {a b : ℝ≥0∞}
    (hint : ∀ m, (∫⁻ x, F m x ∂μ) ≤ a) (hab : a < b * μ S) :
    ∃ x ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, F (φ m) x < b := by
  have hlt : ∃ x ∈ S, liminf (fun m => F m x) atTop < b := by
    by_contra! h
    apply hab.not_ge
    rw [← lintegral_indicator_const hS b]
    refine le_trans ?_ ((lintegral_liminf_le (μ := μ) (u := atTop) hF).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hint)))
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact h x hx
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  obtain ⟨x,hx,hlim⟩ := hlt
  exact ⟨x, hx, extraction_of_frequently_atTop
    (frequently_lt_of_liminf_lt (h := hlim))⟩

/-- Discount the column costs by fixed positive weights before choosing the
anchor. The selected subsequence is the same for all the column bounds. -/
theorem select_anchor {X J : Type} [MeasurableSpace X] [Countable J]
    {μ : Measure X} [SigmaFinite μ]
    (S : Set X) (hS : MeasurableSet S) (h0 : 0 < μ S) (hfin : μ S < ∞)
    (ε : ℝ) (he : 0 < ε)
    (L : ℕ → X → ℝ≥0∞) (D : J → ℕ → X → ℝ≥0∞)
    (hL : ∀ m, Measurable (L m)) (hD : ∀ j m, Measurable (D j m))
    (loss : ∀ m, (∫⁻ x, L m x ∂μ) ≤ ENNReal.ofReal (ε / 4) * μ S)
    (bd : ∀ j, ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ m, (∫⁻ x, D j m x ∂μ) ≤ C) :
    ∃ x ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ m, L (φ m) x ≤ ENNReal.ofReal ε) ∧
      ∀ j, ∃ C : ℝ, ∀ m, D j (φ m) x ≤ ENNReal.ofReal C := by
  choose C hC hb using bd
  let a := ENNReal.ofReal (ε / 4) * μ S
  have ha : 0 < a := ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (by linarith), h0⟩
  obtain ⟨w, hw, hsum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable ha.ne' C
    (fun j => (hC j).ne)
  let U : J → ℕ → X → ℝ≥0∞ := fun j m x => (w j : ℝ≥0∞) * D j m x
  have hU (j : J) (m : ℕ) : Measurable (U j m) := measurable_const.mul (hD j m)
  let F : ℕ → X → ℝ≥0∞ := fun m x => L m x + ∑' j, U j m x
  have hF (m : ℕ) : Measurable (F m) := (hL m).add (Measurable.tsum fun j => hU j m)
  have hint (m : ℕ) : (∫⁻ x, F m x ∂μ) ≤ a + a := by
    unfold F
    rw [lintegral_add_left (hL m), lintegral_tsum (fun j => (hU j m).aemeasurable)]
    refine add_le_add (loss m) ((ENNReal.tsum_le_tsum ?_).trans hsum.le)
    intro j
    unfold U
    rw [lintegral_const_mul _ (hD j m), mul_comm]
    exact mul_le_mul_left (hb j m) _
  have hgap : a + a < ENNReal.ofReal ε * μ S := by
    unfold a
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.mul_lt_mul_left h0.ne' hfin.ne ((ENNReal.ofReal_lt_ofReal_iff he).mpr
      (by linarith))
  obtain ⟨x,hx,φ,hφ,h⟩ := anchor_below hS F hF hint hgap
  refine ⟨x,hx,φ,hφ,fun m => le_trans le_self_add (h m).le,?_⟩
  intro j
  have hw' : (w j : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.mpr (hw j)).ne'
  refine ⟨(ENNReal.ofReal ε / w j).toReal, ?_⟩
  intro m
  rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top ENNReal.ofReal_ne_top hw'),
    ENNReal.le_div_iff_mul_le (Or.inl hw') (Or.inl ENNReal.coe_ne_top), mul_comm]
  have hj : U j (φ m) x ≤ ∑' i, U i (φ m) x := ENNReal.le_tsum j
  exact hj.trans (le_trans le_add_self (h m).le)

end HTOrbit.V
