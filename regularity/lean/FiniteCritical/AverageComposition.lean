import FiniteCritical.AverageJet

/-!
Right composition on the concrete finite jet Hilbert space, including
the change-of-variables estimate. All constants are independent of
the particular choice of actors and the number of interpolation steps.
-/

noncomputable section
namespace Critical.Average

open FiniteOrderTools.Rapid
open MeasureTheory Set
open scoped ContDiff InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℕ} {f : E → E} {a b : ℝ}

def count (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (r : ℕ) : ℝ := Real.sqrt (Fintype.card (Index E r))

theorem count_nonneg (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (r : ℕ) : 0 ≤ count E r := Real.sqrt_nonneg _

theorem count_sq (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (r : ℕ) :
    (count E r)^2 = Fintype.card (Index E r) := Real.sq_sqrt (by positivity)

omit [FiniteDimensional ℝ E] in
theorem Regular.pull (h : Regular r f) (D : E ≃ₜ E) (hd : ContDiff ℝ r D) :
    Regular r (f ∘ D) :=
  ⟨h.cd.comp hd, h.compact.comp_homeomorph D⟩

private def chainFactor (r : ℕ) : ℝ := 2 * r.factorial * 2^r

def pullCost (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (r : ℕ) : ℝ :=
  2 * count E r * chainFactor r

theorem pullCost_nonneg (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (r : ℕ) : 0 ≤ pullCost E r := by
  have := count_nonneg E r
  unfold pullCost chainFactor
  positivity

private theorem energy_le (r : ℕ) (x : E) {A : ℝ} (h : At f r x A) :
    energy r f x ≤ (count E r)^2 * A^2 := by
  calc
    _ ≤ ∑ _ : Index E r, A^2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj : ‖coord j f x‖ ≤ A :=
        (j.2.val.read_le _).trans (h _ (Nat.le_of_lt_succ j.1.isLt))
      simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) hj 2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, count_sq]

theorem energy_pull (h : Regular r f) (hr : 1 ≤ r) (D : E ≃ₜ E)
    (hd : ContDiff ℝ r D) (hs : Size ((D : E → E) - id) r b)
    (hb : b ≤ 1) (hdet : Calculus.detCost E * b ≤ 1/2) (x : E) :
    energy r (f ∘ D) x ≤
      (pullCost E r)^2 * (|(fderiv ℝ D x).det| • energy r f (D x)) := by
  have h1 := (Calculus.half_det_dist hr hd (hs x) hb).trans hdet
  have h2 : 1/2 ≤ Real.sqrt |(fderiv ℝ D x).det| := by
    linarith only [(abs_le.mp h1).1]
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) h2 2
  rw [Real.sq_sqrt (abs_nonneg _)] at h3
  have hc := Calculus.at_comp h.cd hd (at_energy r f (D x)) ((hs x).mono le_rfl hb)
  have hp : At (f ∘ D) r x (chainFactor r * Real.sqrt (energy r f (D x))) :=
    hc.mono le_rfl (le_of_eq (by unfold chainFactor; rw [show (1:ℝ)+1 = 2 by norm_num]; ring))
  refine (energy_le r x hp).trans ?_
  rw [mul_pow, Real.sq_sqrt (energy_nonneg _ _ _), smul_eq_mul]
  calc
    _ = (pullCost E r)^2 * ((1/2)^2 * energy r f (D x)) := by unfold pullCost; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h3 (energy_nonneg _ _ _)) (sq_nonneg _)

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem norm_space_le {v : Space μ r} (ha : 0 ≤ a) (hv : ∀ j, ‖v j‖ ≤ a) :
    ‖v‖ ≤ count E r * a := by
  apply le_of_sq_le_sq _ (mul_nonneg (count_nonneg _ _) ha)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, count_sq]
  calc
    _ ≤ ∑ _ : Index E r, a^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hv i) 2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem jet_size (h : Regular r f) {K : Set E} (hK : IsCompact K)
    (hs : ∀ x ∉ K, f x = 0) (ha : Size f r a) :
    ‖jet μ h‖ ≤ count E r * (Real.sqrt (μ.real K) * a) := by
  have := Calculus.size_nonneg ha
  refine norm_space_le μ (by positivity) ?_
  exact fun j => norm_of_supported hK (jet_spec μ h j)
    (coord_off j hK.isClosed hs) this (coord_le j ha)

/-- A uniform bound for precomposition on the physical Sobolev jets. -/
theorem jet_pull (h : Regular r f) (hr : 1 ≤ r) (D : E ≃ₜ E)
    (hd : ContDiff ℝ r D) (hs : Size ((D : E → E) - id) r b)
    (hb : b ≤ 1) (hdet : Calculus.detCost E * b ≤ 1/2) :
    ‖jet μ (h.pull D hd)‖ ≤ pullCost E r * ‖jet μ h‖ := by
  have hd₁ := Calculus.lower hd hr
  have hd' : ∀ x ∈ Set.univ, HasFDerivWithinAt D (fderiv ℝ D x) Set.univ x :=
    fun x _ => ((hd₁.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt
  have changeVar := integral_image_eq_integral_abs_det_fderiv_smul μ MeasurableSet.univ
    hd' D.injective.injOn (energy r f)
  rw [Set.image_univ_of_surjective D.surjective, setIntegral_univ, setIntegral_univ] at changeVar
  have hi := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ MeasurableSet.univ
    hd' D.injective.injOn (energy r f)
  rw [Set.image_univ_of_surjective D.surjective, integrableOn_univ, integrableOn_univ] at hi
  have hright := hi.mp (h.energy_continuous.integrable_of_hasCompactSupport h.energy_compact)
  have hu := h.pull D hd
  apply le_of_sq_le_sq _ (mul_nonneg (pullCost_nonneg _ _) (norm_nonneg _))
  rw [jet_sq, mul_pow, jet_sq, changeVar, ← integral_const_mul]
  exact integral_mono (hu.energy_continuous.integrable_of_hasCompactSupport hu.energy_compact)
    (hright.const_mul _) (energy_pull h hr D hd hs hb hdet)

end Critical.Average
