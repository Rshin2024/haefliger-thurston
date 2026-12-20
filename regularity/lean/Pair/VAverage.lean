import Pair.VBase

/-! # A common anchor for the fiber averages of the loss and column costs -/
noncomputable section
namespace HTPair.V

open MeasureTheory
open scoped ENNReal

variable {G J Y Z : Type} [Group G] [MeasurableSpace Y] [MeasurableSpace Z]
    {s : HTOrbit.V.Space G} {ν : Measure Y} {σ : Measure Z}
    [IsFiniteMeasure ν] [IsProbabilityMeasure σ]

omit [IsFiniteMeasure ν] in
/-- Averaging over the fiber and then over the base costs at most the integral
on the orbit space, by the domination in the fiber data. -/
theorem Fiber.lintegral_le (f : Fiber s ν σ) {u : s.X → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ y, ∫⁻ z, u (f.point (y,z)) ∂σ ∂ν) ≤ ∫⁻ x, u x ∂s.μ := by
  calc
    _ = ∫⁻ p, u (f.point p) ∂ν.prod σ :=
      (lintegral_prod (fun p => u (f.point p)) (hu.comp f.point_meas).aemeasurable).symm
    _ = ∫⁻ x, u x ∂Measure.map f.point (ν.prod σ) :=
      (lintegral_map hu f.point_meas).symm
    _ ≤ _ := lintegral_mono' f.push le_rfl

/-- Choose one base point and one increasing subsequence. The section of C is
conull on the chosen fiber and every tag has a uniform bound on this subsequence. -/
theorem select_anchor [Countable J]
    (f : Fiber s ν σ) (B : Set Y) (hB : MeasurableSet B) (h0 : 0 < ν B)
    (C : Set (Y × Z)) (hC : MeasurableSet C) (hc : ∀ᵐ p ∂ν.prod σ, p ∈ C)
    (L : ℕ → s.X → ℝ≥0∞) (D : J → ℕ → s.X → ℝ≥0∞)
    (hL : ∀ m, Measurable (L m)) (hD : ∀ j m, Measurable (D j m))
    (loss : ∀ m, (∫⁻ x, L m x ∂s.μ) ≤ ENNReal.ofReal ((1/4 : ℝ)/4) * ν B)
    (bd : ∀ j, ∃ c : ℝ≥0∞, c < ∞ ∧ ∀ m, (∫⁻ x, D j m x ∂s.μ) ≤ c) :
    ∃ y ∈ B, (∀ᵐ z ∂σ, (y,z) ∈ C) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ m, (∫⁻ z, L (φ m) (f.point (y,z)) ∂σ) ≤ ENNReal.ofReal (1/4)) ∧
      ∀ j, ∃ c : ℝ, ∀ m, (∫⁻ z, D j (φ m) (f.point (y,z)) ∂σ) ≤ ENNReal.ofReal c := by
  have hsec : ∀ᵐ y ∂ν, ∀ᵐ z ∂σ, (y,z) ∈ C :=
    (Measure.ae_prod_mem_iff_ae_ae_mem hC).mp hc
  obtain ⟨N, hN, hmN, hνN⟩ := exists_measurable_superset_of_null (ae_iff.mp hsec)
  have hmass : ν (B \ N) = ν B := measure_sdiff_null hνN
  let l (m : ℕ) (y : Y) := ∫⁻ z, L m (f.point (y,z)) ∂σ
  let d (j : J) (m : ℕ) (y : Y) := ∫⁻ z, D j m (f.point (y,z)) ∂σ
  have hl (m : ℕ) : Measurable (l m) :=
    ((hL m).comp f.point_meas).lintegral_prod_right'
  have hd (j : J) (m : ℕ) : Measurable (d j m) :=
    ((hD j m).comp f.point_meas).lintegral_prod_right'
  have hloss (m : ℕ) :
      (∫⁻ y, l m y ∂ν) ≤ ENNReal.ofReal ((1/4 : ℝ)/4) * ν (B \ N) := by
    rw [hmass]
    exact (f.lintegral_le (hL m)).trans (loss m)
  have hbd (j : J) : ∃ c : ℝ≥0∞, c < ∞ ∧ ∀ m, (∫⁻ y, d j m y ∂ν) ≤ c := by
    obtain ⟨c, hfin, hb⟩ := bd j
    exact ⟨c, hfin, fun m => (f.lintegral_le (hD j m)).trans (hb m)⟩
  obtain ⟨y, hy, φ, hφ, hφl, hφd⟩ :=
    HTOrbit.V.select_anchor (μ := ν) (B \ N) (hB.inter hmN.compl) (by rwa [hmass])
      (measure_lt_top ν _) (1/4) (by norm_num) l d hl hd hloss hbd
  exact ⟨y, hy.1, not_not.mp (fun h => hy.2 (hN h)), φ, hφ, hφl, hφd⟩

end HTPair.V
