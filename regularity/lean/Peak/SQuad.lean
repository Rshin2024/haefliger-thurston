import Peak.SBase
import Peak.WBase
import Family.SRound

/-! Uniform quadrature for a compact family of continuous tests. -/
noncomputable section
namespace Peak
open Set MeasureTheory
open scoped Function

section Compact
variable {X P : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace P] [CompactSpace P]

/-- Choose a single finite measurable partition on which all tests have small variation.
The center of a cell is in the original open patch and need not remain in the cell. -/
private theorem sQuadCover (f : P → X → ℝ) (hf : Continuous (Function.uncurry f))
    {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Fin n → Set X),
      (∀ j, MeasurableSet (V j)) ∧ Pairwise (Disjoint on V) ∧
      (⋃ j, V j) = univ ∧ ∀ j, ∀ y ∈ V j, ∀ p, |f p (x j) - f p y| ≤ ε := by
  classical
  have patches (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ p, |f p x - f p y| ≤ ε := by
    let W : Set (P × X) := {z | |f z.1 x - f z.1 z.2| < ε}
    have hcx : Continuous (fun z : P × X => f z.1 x) :=
      hf.comp (continuous_fst.prodMk continuous_const)
    have ho : IsOpen W := isOpen_lt (hcx.sub hf).abs continuous_const
    have hsub : (univ : Set P) ×ˢ {x} ⊆ W := by
      rintro ⟨p, y⟩ ⟨_, hy⟩
      have hy' : y = x := hy
      subst y
      simpa [W] using he
    obtain ⟨A, U, _, hU, hA, hx, hAU⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton ho hsub
    refine ⟨U, hU, hx (mem_singleton x), ?_⟩
    intro y hy p
    exact le_of_lt (show (p, y) ∈ W from hAU ⟨hA (mem_univ p), hy⟩)
  choose U ho hx hu using patches
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  let n := Fintype.card ↥s
  let e : ↥s ≃ Fin n := Fintype.equivFin ↥s
  let x : Fin n → X := fun j => (e.symm j).val
  let V : Fin n → Set X := fun j => U (x j)
  refine ⟨n, x, disjointed V, ?_, disjoint_disjointed V, ?_, ?_⟩
  · intro j
    rw [disjointed_eq_inter_compl]
    exact (ho (x j)).measurableSet.inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        (ho (x k)).measurableSet.compl)
  · rw [iUnion_disjointed]
    apply eq_univ_of_forall
    intro y
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hs (mem_univ y))
    obtain ⟨hzs, hyz⟩ := mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨e ⟨z, hzs⟩, ?_⟩
    simpa only [V, x, Equiv.symm_apply_apply] using hyz
  · intro j y hy p
    exact hu (x j) y (disjointed_subset V j hy) p

/-- Weights are normalized cell masses. -/
private theorem sQuadWeighted (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]
    (f : P → X → ℝ) (hf : Continuous (Function.uncurry f)) {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (_ : Nonempty (Fin n)) (x : Fin n → X) (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ p, |(∑ i, w i * f p (x i)) - (∫ y, f p y ∂μ) / μ.real univ| ≤ ε := by
  obtain ⟨n, x, V, hm, hd, hu, hosc⟩ := sQuadCover f hf he
  have hp : 0 < μ.real univ := measureReal_univ_pos
  have hmass : ∑ j, μ.real (V j) = μ.real univ := by
    rw [← measureReal_iUnion_fintype hd hm, hu]
  let w := fun j => μ.real (V j) / μ.real univ
  have hsum : ∑ j, w j = 1 := by
    unfold w
    rw [← Finset.sum_div, hmass, div_self hp.ne']
  have hn : Nonempty (Fin n) := by
    by_contra h
    have : IsEmpty (Fin n) := not_nonempty_iff.mp h
    simp at hsum
  refine ⟨n, hn, x, w, fun _ => div_nonneg measureReal_nonneg hp.le, hsum, ?_⟩
  intro p
  have hc : Continuous (f p) := hf.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (f p) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI : (∫ y, f p y ∂μ) = ∑ j, ∫ y in V j, f p y ∂μ := by
    have h := integral_iUnion_fintype hm hd (μ := μ) (f := f p) (fun _ => hi.integrableOn)
    rwa [hu, setIntegral_univ] at h
  have hcell (j : Fin n) :
      |μ.real (V j) * f p (x j) - ∫ y in V j, f p y ∂μ| ≤ ε * μ.real (V j) := by
    have h := norm_setIntegral_le_of_norm_le_const
      (f := fun y => f p (x j) - f p y) (measure_lt_top μ (V j))
      (C := ε) (fun y hy => by rw [Real.norm_eq_abs]; exact hosc j y hy p)
    rw [integral_sub (integrable_const _) hi.integrableOn, setIntegral_const,
      smul_eq_mul, Real.norm_eq_abs] at h
    exact h
  have hw : (∑ j, w j * f p (x j)) = (∑ j, μ.real (V j) * f p (x j)) / μ.real univ := by
    simp only [w, div_mul_eq_mul_div, Finset.sum_div]
  rw [hw, ← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp, hI, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| calc
    _ ≤ ∑ j, ε * μ.real (V j) := Finset.sum_le_sum fun j _ => hcell j
    _ = ε * μ.real univ := by rw [← Finset.mul_sum, hmass]

end Compact

/-- One uniform finite sample suffices for every parameter in a compact space. -/
theorem squad {d : Shape} {P : Type} [TopologicalSpace P] [CompactSpace P]
    (f : P → SDir d → ℝ) (hf : Continuous (Function.uncurry f)) {ε : ℝ} (he : 0 < ε) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (x : Ω → SDir d),
      ∀ p, |avg (fun i => f p (x i)) - sAvg (f p)| ≤ ε := by
  have : NeZero (sMeasure d) := ⟨Measure.toSphere_ne_zero volume⟩
  obtain ⟨n, hn, x, w, hw, hs, happrox⟩ :=
    sQuadWeighted (sMeasure d) f hf (half_pos he)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hpos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨Ω, hΩ, hΩ', y, hy⟩ := HTFamily.sRound w hw hs hpos (half_pos he)
  refine ⟨Ω, hΩ, hΩ', fun i => x (y i), ?_⟩
  intro p
  have hb (i : Fin n) : |f p (x i)| ≤ max B 1 := by
    rw [← Real.norm_eq_abs]
    exact (hB (p, x i) (mem_univ _)).trans (le_max_left _ _)
  have h1 : |avg (fun i => f p (x (y i))) - ∑ j, w j * f p (x j)| ≤ ε / 2 :=
    hy (fun i => f p (x i)) hb
  exact (abs_sub_le _ (∑ j, w j * f p (x j)) _).trans
    ((add_le_add h1 (happrox p)).trans (add_halves ε).le)

end Peak
