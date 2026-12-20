import FiniteCritical.SpectralL2

/-!
The small-set expansion in equation (5). We use the pointwise upper bound
on a half-density and preservation of the L² norm to obtain the needed
integral lower bound. The final result holds for outer measure.
-/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace Critical.Spectral

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {s t B D : Set α} {C b L : ℝ}

/-- The only test-vector properties needed of a local half-density action.
Here B contains the source and D contains all the images. -/
structure IndicatorAction (μ : Measure α) (B D : Set α) (C : ℝ)
    (g : α → α) (U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop where
  measurable : Measurable g
  maps : Set.MapsTo g B D
  norm : ∀ (s : Set α) (hs : MeasurableSet s) (hf : μ s ≠ ∞), s ⊆ B →
    ‖U (unitInd hs hf)‖ = ‖unitInd hs hf‖
  bounds : ∀ (s : Set α) (hs : MeasurableSet s) (hf : μ s ≠ ∞), s ⊆ B →
    ∀ᵐ y ∂μ, 0 ≤ U (unitInd hs hf) y ∧
      U (unitInd hs hf) y ≤ C * (g '' s).indicator (fun _ => (1 : ℝ)) y

/-- Verify the test-vector bounds from an explicit half-density formula. -/
theorem indicatorAction_of_equiv {g : α ≃ᵐ α}
    {U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {J : α → ℝ}
    (hg : Set.MapsTo g B D) (hJ : ∀ x ∈ B, 0 ≤ J (g x) ∧ J (g x) ≤ C)
    (hnorm : ∀ (s : Set α) (hs : MeasurableSet s) (hf : μ s ≠ ∞), s ⊆ B →
      ‖U (unitInd hs hf)‖ = ‖unitInd hs hf‖)
    (hU : ∀ (s : Set α) (hs : MeasurableSet s) (hf : μ s ≠ ∞), s ⊆ B →
      ∀ᵐ y ∂μ, U (unitInd hs hf) y = J y * s.indicator (fun _ => (1 : ℝ)) (g.symm y)) :
    IndicatorAction μ B D C g U := by
  refine ⟨g.measurable, hg, hnorm, ?_⟩
  intro r hr hf hs
  filter_upwards [hU r hr hf hs] with y hy
  have him : g '' r = g.symm ⁻¹' r := g.toEquiv.image_eq_preimage_symm r
  rw [hy, him]
  by_cases h : g.symm y ∈ r
  · have hj := hJ (g.symm y) (hs h)
    simpa [h] using hj
  · simp [h]

theorem IndicatorAction.integral_lower {g : α → α} {U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hu : IndicatorAction μ B D C g U) (hc : 0 ≤ C)
    (hs : MeasurableSet s) (hf : μ s ≠ ∞) (hsub : s ⊆ B)
    (ht : MeasurableSet t) (htf : μ t ≠ ∞) (himg : g '' s ⊆ t) :
    ‖unitInd hs hf‖ ^ 2 ≤ C * ⟪unitInd ht htf, U (unitInd hs hf)⟫_ℝ := by
  let a := U (unitInd hs hf)
  let e := unitInd ht htf
  calc
    ‖unitInd hs hf‖ ^ 2 = ⟪a, a⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq, hu.norm _ _ _ hsub]
    _ ≤ C * ⟪e, a⟫_ℝ := by
      rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
      apply integral_mono_ae (L2.integrable_inner a a) ((L2.integrable_inner e a).const_mul C)
      filter_upwards [hu.bounds s hs hf hsub, indicatorConstLp_coeFn (p := 2)
        (hs := ht) (hμs := htf) (c := (1 : ℝ))] with x hx he
      rw [Real.inner_apply, Real.inner_apply, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hx.1
      apply hx.2.trans
      apply mul_le_mul_of_nonneg_left _ hc
      change _ ≤ (indicatorConstLp 2 ht htf (1 : ℝ)) x
      rw [he]
      by_cases h : x ∈ g '' s
      · simp [h, himg h]
      · by_cases h' : x ∈ t <;> simp [h, h']

section Average
variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {g : ι → α → α}
    {U : ι → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

/-- Lower bound for the average by testing against a common receiving set. -/
theorem average_lower (hc : 0 ≤ C) (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (hu : ∀ i, IndicatorAction μ B D C (g i) (U i))
    (hs : MeasurableSet s) (hf : μ s ≠ ∞) (hsub : s ⊆ B)
    (ht : MeasurableSet t) (htf : μ t ≠ ∞) (himg : ∀ i, g i '' s ⊆ t) :
    ‖unitInd hs hf‖ ^ 2 ≤ C * ⟪unitInd ht htf, (∑ i, w i • U i) (unitInd hs hf)⟫_ℝ := by
  rw [sum_apply, inner_sum, Finset.mul_sum]
  calc
    _ = ∑ i, w i * ‖unitInd hs hf‖ ^ 2 := by
      rw [← Finset.sum_mul, hw', one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [smul_apply, inner_smul_right, mul_left_comm C]
      exact mul_le_mul_of_nonneg_left ((hu i).integral_lower hc hs hf hsub ht htf (himg i)) (hw i)

/-- Elementary cancellation, including the case of a zero input vector. -/
theorem expand_algebra {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 0 ≤ C) (hb : 0 < b) (hL : 0 ≤ L) (hsmall : L * (C * (2*b)) ^ 2 ≤ 1)
    (h : x ^ 2 ≤ C * (y * ((2*b)*x))) :
    L * x ^ 2 ≤ y ^ 2 := by
  have hxy : x ≤ (C * (2*b))*y := by
    rcases hx.eq_or_lt with he | hp
    · rw [← he]
      positivity
    · apply (mul_le_mul_iff_left₀ hp).mp
      rw [← sq]
      exact h.trans_eq (by ring)
  calc
    _ ≤ L * ((C * (2*b))*y)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) hL
    _ = (L * (C * (2*b))^2) * y^2 := by rw [mul_pow, mul_assoc]
    _ ≤ 1 * y^2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
    _ = _ := one_mul _

/-- Equation (5), first for measurable input and any finite-measure receiving set. -/
theorem average_expands_to {R K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hc : 0 ≤ C) (hb : 0 < b) (hL : 0 ≤ L) (hsmall : L * (C * (2*b)) ^ 2 ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (hu : ∀ i, IndicatorAction μ B D C (g i) (U i))
    (hP : ∑ i, w i • U i = R + K) (hK : HasFiniteRank K) (hR : ‖R‖ ≤ b) :
    ∃ v : ℝ, 0 < v ∧ ∀ s t : Set α, MeasurableSet s → μ s ≠ ∞ → s ⊆ B → μ.real s ≤ v →
      MeasurableSet t → μ t ≠ ∞ → (∀ i, g i '' s ⊆ t) → L * μ.real s ≤ μ.real t := by
  obtain ⟨v, hv, h⟩ := small_average hP hK hb hR
  refine ⟨v, hv, ?_⟩
  intro a d ha haf hsub hs hd hdf himg
  have hlo := average_lower hc hw hw' hu ha haf hsub hd hdf himg
  have hi := norm_inner_le_norm (𝕜 := ℝ) (unitInd hd hdf)
    ((∑ i, w i • U i) (unitInd ha haf))
  rw [Real.norm_eq_abs] at hi
  have hup := (le_abs_self _).trans <| hi.trans <|
    mul_le_mul_of_nonneg_left (h a ha haf hs) (norm_nonneg _)
  rw [← unitInd_norm_sq ha haf, ← unitInd_norm_sq hd hdf]
  exact expand_algebra (norm_nonneg _) (norm_nonneg _) hc hb hL hsmall
    (hlo.trans (mul_le_mul_of_nonneg_left hup hc))

/-- A measurable hull preserving both the input volume and a prescribed measurable target.
This step lets us phrase (5) in terms of outer measure for arbitrary subsets. -/
theorem hull_with_target (hB : MeasurableSet B)
    (hg : ∀ i, Measurable (g i)) (hsub : s ⊆ B) (ht : MeasurableSet t)
    (himg : ∀ i, g i '' s ⊆ t) :
    ∃ a, MeasurableSet a ∧ s ⊆ a ∧ a ⊆ B ∧ μ a = μ s ∧ ∀ i, g i '' a ⊆ t := by
  let a := (toMeasurable μ s ∩ B) ∩ ⋂ i, g i ⁻¹' t
  have hsa : s ⊆ a := by
    intro x hx
    exact ⟨⟨subset_toMeasurable μ s hx, hsub hx⟩,
      Set.mem_iInter.mpr (fun i => himg i ⟨x, hx, rfl⟩)⟩
  refine ⟨a, ((measurableSet_toMeasurable μ s).inter hB).inter
    (MeasurableSet.iInter (fun i => (hg i) ht)), hsa, fun _ h => h.1.2, ?_, ?_⟩
  · exact le_antisymm ((measure_mono (show a ⊆ toMeasurable μ s from
      fun _ h => h.1.1)).trans_eq (measure_toMeasurable s)) (measure_mono hsa)
  · rintro i _ ⟨x, hx, rfl⟩
    exact Set.mem_iInter.mp hx.2 i

/-- Small-set expansion in outer measure from an average with a small operator part
and a finite-rank part. No extra non-null input condition is required. -/
theorem average_expands {R K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hB : MeasurableSet B) (hBf : μ B ≠ ∞) (hDf : μ D ≠ ∞)
    (hc : 0 ≤ C) (hb : 0 < b) (hL : 0 ≤ L) (hsmall : L * (C * (2*b)) ^ 2 ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (hu : ∀ i, IndicatorAction μ B D C (g i) (U i))
    (hP : ∑ i, w i • U i = R + K) (hK : HasFiniteRank K) (hR : ‖R‖ ≤ b) :
    ∃ v : ℝ, 0 < v ∧ ∀ s : Set α, s ⊆ B → μ.real s ≤ v →
      L * μ.real s ≤ μ.real (⋃ i, g i '' s) := by
  obtain ⟨v, hv, he⟩ := average_expands_to hc hb hL hsmall hw hw' hu hP hK hR
  refine ⟨v, hv, ?_⟩
  intro a hsub hs
  let t := ⋃ i, g i '' a
  have htd : t ⊆ D := by
    intro x hx
    obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    exact (hu i).maps (hsub hy)
  have ht : μ (toMeasurable μ t) ≠ ∞ := by
    rw [measure_toMeasurable]
    exact measure_ne_top_of_subset htd hDf
  obtain ⟨r, hr, _, hrB, hm, hh⟩ := hull_with_target (μ := μ) hB
    (fun i => (hu i).measurable) hsub (measurableSet_toMeasurable μ t)
    (fun i => (Set.subset_iUnion (fun j => g j '' a) i).trans (subset_toMeasurable μ t))
  have heq : μ.real r = μ.real a := congrArg ENNReal.toReal hm
  have out := he r (toMeasurable μ t) hr (measure_ne_top_of_subset hrB hBf) hrB
    (heq.trans_le hs) (measurableSet_toMeasurable μ t) ht hh
  rw [heq, measureReal_def (μ := μ) (s := toMeasurable μ t), measure_toMeasurable] at out
  exact out

end Average
end Critical.Spectral

