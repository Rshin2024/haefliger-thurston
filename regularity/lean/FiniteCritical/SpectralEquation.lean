import FiniteCritical.SpectralLocal

/-! Equations (4) and (5) for the same family of smooth compactly supported motions. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace Critical.Spectral

section LocalEquality

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {B D : Set α} {C b L : ℝ}
  [Fintype ι] {g : ι → α → α} {w : ι → ℝ} {U : ι → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

/-- It suffices to have the operator decomposition on indicators supported in B.
A common correction vanishing on these vectors extends the identity of averages
without imposing conditions on the original actions off B. -/
theorem local_average_expands {R K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hB : MeasurableSet B) (hBf : μ B ≠ ∞) (hDf : μ D ≠ ∞)
    (hc : 0 ≤ C) (hb : 0 < b) (hL : 0 ≤ L) (hsmall : L * (C * (2*b)) ^ 2 ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (hu : ∀ i, IndicatorAction μ B D C (g i) (U i))
    (hP : ∀ (s : Set α) (hs : MeasurableSet s) (hf : μ s ≠ ∞), s ⊆ B →
      (∑ i, w i • U i (unitInd hs hf)) = R (unitInd hs hf) + K (unitInd hs hf))
    (hK : HasFiniteRank K) (hR : ‖R‖ ≤ b) :
    ∃ v : ℝ, 0 < v ∧ ∀ s : Set α, s ⊆ B → μ.real s ≤ v →
      L * μ.real s ≤ μ.real (⋃ i, g i '' s) := by
  let Z := R + K - ∑ i, w i • U i
  let V i := U i + Z
  have agree (i : ι) (s : Set α) (hs : MeasurableSet s) (hf : μ s ≠ ∞) (h : s ⊆ B) :
      V i (unitInd hs hf) = U i (unitInd hs hf) := by
    simp only [V, Z, add_apply, sub_apply, sum_apply, smul_apply, hP s hs hf h, sub_self, add_zero]
  have hv (i : ι) : IndicatorAction μ B D C (g i) (V i) := by
    refine ⟨(hu i).measurable, (hu i).maps, ?_, ?_⟩
    · intro s hs hf h
      rw [agree i s hs hf h]
      exact (hu i).norm s hs hf h
    · intro s hs hf h
      rw [agree i s hs hf h]
      exact (hu i).bounds s hs hf h
  have hsum : ∑ i, w i • V i = R + K := by
    simp only [V, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw', one_smul]
    exact add_sub_cancel _ _
  exact average_expands hB hBf hDf hc hb hL hsmall hw hw' hv hsum hK hR

end LocalEquality

section EquationFive
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {r : ℕ} {b L : ℝ}

/-- Analytic expansion under an explicit tolerance on the average norm. -/
theorem LocalAverage.expands {p : Distribution (E ≃ₜ E)}
    {hg : ∀ i, Good r b (p.actor i)} {R K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hP : LocalAverage μ p hg R K) (hK : HasFiniteRank K) (hR : ‖R‖ ≤ b)
    (hb : 0 < b) (hb' : b ≤ 1) (hL : 0 ≤ L) (hsmall : L * (2 * (2*b)) ^ 2 ≤ 1)
    (hj : ∀ i y, invHalfJac (p.actor i) y ≤ 2) :
    ∃ v : ℝ, 0 < v ∧ ∀ s : Set E, s ⊆ closedBall 0 2 → μ.real s ≤ v →
      L * μ.real s ≤ μ.real (⋃ i, p.actor i '' s) := by
  have hact i := halfDensity_indicatorAction μ (p.actor i) (hg i).forward_one
    (hg i).inverse_one ((hg i).maps_two_three hb') (fun x _ => hj i _)
  apply local_average_expands isClosed_closedBall.measurableSet
    measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne
    (by norm_num) hb hL hsmall p.nonneg p.mass hact _ hK hR
  intro s hs hf hsub
  exact hP _ (local_indicator hs hf hsub)


/-- Choose the tolerance before invoking the restricted spectral gap. -/
theorem expansion_budget (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {t : ℝ} (ht : 0 < t) (hL : 1 < L) :
    ∃ b : ℝ, 0 < b ∧ b ≤ t ∧ b ≤ 1/32 ∧ L * (2 * (2*b)) ^ 2 ≤ 1 ∧
      ∀ {r : ℕ} {g : E ≃ₜ E}, Good r b g → ∀ y, invHalfJac g y ≤ 2 := by
  obtain ⟨δ, hd, hj⟩ := jacobian_threshold E
  have hLp : 0 < L := zero_lt_one.trans hL
  let b := min (min t δ) (min (1/32) (1/(4*L)))
  have hb : 0 < b := by unfold b; positivity
  have h1 : b ≤ t := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : b ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : b ≤ 1/32 := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : b ≤ 1/(4*L) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨b, hb, h1, h3, ?_, fun hg => hj hg h2⟩
  have hmul : L * (2 * (2*b)) ≤ 1 := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * L)).mp h4
    linarith
  rw [sq, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans (by linarith)

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {π : G →* (H →L[ℝ] H)}

/-- Equations (4) and (5) together. The same probability provides the expansion
and the small operator plus finite rank. The cutoff threshold may be prescribed
in advance, independently of the target expansion factor. -/
theorem AffineChart.equations_four_five (X : AffineChart μ π) (hgap : BISGInput π)
    (r : ℕ) {t : ℝ} (ht : 0 < t) (hL : 1 < L) :
    ∃ (b : ℝ) (p : Distribution (E ≃ₜ E)) (hg : ∀ i, Good r b (p.actor i))
      (R K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (v : ℝ), 0 < b ∧ b ≤ t ∧ b ≤ 1/32 ∧
      LocalAverage μ p hg R K ∧ ‖R‖ ≤ b ∧ HasFiniteRank K ∧ 0 < v ∧
      ∀ s : Set E, s ⊆ closedBall 0 2 → μ.real s ≤ v →
        L * μ.real s ≤ μ.real (⋃ i, p.actor i '' s) := by
  obtain ⟨b, hb, hbt, h32, hsmall, hj⟩ := expansion_budget E ht hL
  obtain ⟨p, hg, R, K, he, hr, hk⟩ := X.equation_four hgap r hb
  obtain ⟨v, hv, hall⟩ := he.expands hk hr hb (by linarith) (by linarith) hsmall
    (fun i => hj (hg i))
  exact ⟨b, p, hg, R, K, v, hb, hbt, h32, he, hr, hk, hv, hall⟩

end EquationFive
end Critical.Spectral

