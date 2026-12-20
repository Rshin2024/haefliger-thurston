import FiniteCritical.Spectral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Absolute continuity and uniform smallness of finite-rank operators on indicators. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace Critical.Spectral

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}

/-- Real indicator of a set of finite measure, as a vector of L². -/
abbrev unitInd (hs : MeasurableSet s) (hf : μ s ≠ ∞) : Lp ℝ 2 μ :=
  indicatorConstLp 2 hs hf (1 : ℝ)

theorem unitInd_norm_sq (hs : MeasurableSet s) (hf : μ s ≠ ∞) :
    ‖unitInd hs hf‖ ^ 2 = μ.real s := by
  rw [← real_inner_self_eq_norm_sq]
  simpa [unitInd] using L2.inner_indicatorConstLp_one_indicatorConstLp_one
    (𝕜 := ℝ) hs hs hf hf

/-- Absolute continuity, with a real threshold usable uniformly for all finite-measure sets. -/
theorem small_square_integral (f : Lp ℝ 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ ∀ s : Set α, μ s ≠ ∞ → μ.real s ≤ v →
      (∫ x in s, (f x) ^ 2 ∂μ) ≤ ε := by
  have hi := (Lp.memLp f).integrable_sq
  have hp : 0 ≤ᵐ[μ] (fun x => (f x) ^ 2) := Eventually.of_forall (fun _ => sq_nonneg _)
  have hfin := ((hasFiniteIntegral_iff_ofReal hp).mp hi.hasFiniteIntegral).ne
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin
    (ENNReal.ofReal_pos.mpr hε).ne'
  let d : ℝ≥0∞ := min δ 1
  have hd : 0 < d := lt_min hδ zero_lt_one
  have hd' : d ≠ ∞ := ne_of_lt ((min_le_right δ 1).trans_lt ENNReal.one_lt_top)
  have hdpos := ENNReal.toReal_pos hd.ne' hd'
  refine ⟨d.toReal / 2, half_pos hdpos, ?_⟩
  intro t ht hv
  have htδ : μ t < δ :=
    ((ENNReal.toReal_lt_toReal ht hd').mp (hv.trans_lt (half_lt_self hdpos))).trans_le
      (min_le_left δ 1)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hp) hi.restrict.1]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsmall t htδ).le).trans_eq
    (ENNReal.toReal_ofReal hε.le)

/-- The square norm of the restricted vector equals the local square integral. -/
theorem norm_cut_sq (f : Lp ℝ 2 μ) (hs : MeasurableSet s) :
    ‖((Lp.memLp f).indicator hs).toLp _‖ ^ 2 = ∫ x in s, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [((Lp.memLp f).indicator hs).coeFn_toLp] with x hx
  rw [hx, Real.inner_apply]
  by_cases h : x ∈ s <;> simp [h, sq]

/-- Cauchy–Schwarz against a fixed test, localized to the given set. -/
theorem unitInd_test_le (f : Lp ℝ 2 μ) (hs : MeasurableSet s) (hf : μ s ≠ ∞) :
    ‖⟪unitInd hs hf, f⟫_ℝ‖ ≤
      ‖unitInd hs hf‖ * ‖((Lp.memLp f).indicator hs).toLp _‖ := by
  have he : ⟪unitInd hs hf, f⟫_ℝ =
      ⟪unitInd hs hf, ((Lp.memLp f).indicator hs).toLp _⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hf) (c := (1 : ℝ)),
      ((Lp.memLp f).indicator hs).coeFn_toLp] with x hx hy
    rw [hy]
    by_cases h : x ∈ s
    · simp [h]
    · simp [unitInd, hx, h]
  rw [he]
  exact norm_inner_le_norm _ _

/-- Normalized indicators tend weakly to zero, uniformly over sufficiently small sets. -/
theorem unitInd_weak_small (f : Lp ℝ 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ ∀ (s : Set α) (hs : MeasurableSet s) (hf : μ s ≠ ∞), μ.real s ≤ v →
      ‖⟪unitInd hs hf, f⟫_ℝ‖ ≤ ε * ‖unitInd hs hf‖ := by
  obtain ⟨v, hv, he⟩ := small_square_integral f (sq_pos_of_pos hε)
  refine ⟨v, hv, ?_⟩
  intro t ht ht' h
  have hnorm : ‖((Lp.memLp f).indicator ht).toLp _‖ ≤ ε :=
    le_of_sq_le_sq ((norm_cut_sq f ht).trans_le (he t ht' h)) hε.le
  rw [mul_comm ε]
  exact (unitInd_test_le f ht ht').trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))

/-- A common positive threshold, including for the empty index type. -/
theorem common_threshold {ι : Type*} [Fintype ι] (v : ι → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ d : ℝ, 0 < d ∧ ∀ i, d ≤ v i := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, zero_lt_one, isEmptyElim⟩
  | inr h =>
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
    exact ⟨v i, hv i, fun j => hi j (Finset.mem_univ j)⟩

section Tests
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A finite set of adjoint tests bounds the entire output norm. -/
theorem HasFiniteRank.tests {K : Lp ℝ 2 μ →L[ℝ] F} (hk : HasFiniteRank K) :
    ∃ (n : ℕ) (w : Fin n → Lp ℝ 2 μ), ∀ x, ‖K x‖ ≤ ∑ i, ‖⟪x, w i⟫_ℝ‖ := by
  obtain ⟨V, hV, hKV⟩ := hk
  let b := stdOrthonormalBasis ℝ V
  refine ⟨Module.finrank ℝ V, fun i => K.adjoint (b i : F), ?_⟩
  intro x
  let y : V := ⟨K x, hKV x⟩
  calc
    ‖K x‖ = ‖y‖ := rfl
    _ = ‖∑ i, (b.repr y i) • b i‖ := by rw [b.sum_repr y]
    _ ≤ ∑ i, ‖(b.repr y i) • b i‖ := norm_sum_le _ _
    _ = ∑ i, ‖⟪x, K.adjoint (b i : F)⟫_ℝ‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul, b.norm_eq_one, mul_one, b.repr_apply_apply, V.coe_inner,
        K.adjoint_inner_right, real_inner_comm]

/-- Finite-rank part of (4), in the uniform small-volume form needed in (5). -/
theorem HasFiniteRank.indicator_small {K : Lp ℝ 2 μ →L[ℝ] F} (hk : HasFiniteRank K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ ∀ (s : Set α) (hs : MeasurableSet s) (hf : μ s ≠ ∞), μ.real s ≤ v →
      ‖K (unitInd hs hf)‖ ≤ ε * ‖unitInd hs hf‖ := by
  obtain ⟨n, w, hw⟩ := hk.tests
  let a : ℝ := ε / (n + 1 : ℝ)
  have ha : 0 < a := div_pos hε (by positivity)
  choose v hv he using fun i => unitInd_weak_small (w i) ha
  obtain ⟨d, hd, hdv⟩ := common_threshold v hv
  refine ⟨d, hd, ?_⟩
  intro t ht ht' h
  have hna : n * a ≤ ε := by
    unfold a
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < n + 1)]
    rw [mul_comm, mul_add, mul_one]
    exact le_add_of_nonneg_right hε.le
  calc
    ‖K (unitInd ht ht')‖ ≤ ∑ i, ‖⟪unitInd ht ht', w i⟫_ℝ‖ := hw _
    _ ≤ ∑ _i : Fin n, a * ‖unitInd ht ht'‖ :=
      Finset.sum_le_sum fun i _ => he i t ht ht' (h.trans (hdv i))
    _ = (n * a) * ‖unitInd ht ht'‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ ≤ ε * ‖unitInd ht ht'‖ := mul_le_mul_of_nonneg_right hna (norm_nonneg _)

theorem small_average {P R K : Lp ℝ 2 μ →L[ℝ] F}
    (h : P = R + K) (hK : HasFiniteRank K) {b : ℝ} (hb : 0 < b) (hR : ‖R‖ ≤ b) :
    ∃ v : ℝ, 0 < v ∧ ∀ (s : Set α) (hs : MeasurableSet s) (hf : μ s ≠ ∞), μ.real s ≤ v →
      ‖P (unitInd hs hf)‖ ≤ (2*b) * ‖unitInd hs hf‖ := by
  obtain ⟨v, hv, hk⟩ := hK.indicator_small hb
  refine ⟨v, hv, ?_⟩
  intro t ht ht' he
  rw [h, add_apply, two_mul, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (R.le_of_opNorm_le hR _) (hk _ ht ht' he))

end Tests
end Critical.Spectral

