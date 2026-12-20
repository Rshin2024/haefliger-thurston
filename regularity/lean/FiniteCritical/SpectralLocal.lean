import FiniteCritical.SpectralAverage
import FiniteCritical.SpectralCutoff
import FiniteCritical.SpectralJacobian

/-! Corollary C in a local projective chart implies both estimates (4) and (5). -/
noncomputable section
open MeasureTheory Metric Set Filter FiniteOrderTools.Rapid
open scoped Topology InnerProductSpace ENNReal ContDiff

namespace Critical.Spectral

section Geometry
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {b : ℝ} {g : E ≃ₜ E}

theorem Good.maps_two_three (hg : Good r b g) (hb : b ≤ 1) :
    MapsTo g (closedBall (0 : E) 2) (closedBall 0 3) := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx ⊢
  exact (norm_le_norm_sub_add (g x) x).trans ((add_le_add (hg.moves x) hx).trans (by linarith))

theorem Good.lipschitz (hg : Good r b g) (hb : b ≤ 1) (x y : E) :
    dist (g x) (g y) ≤ 2 * dist x y := by
  let u := (g : E → E) - id
  have hu : ContDiff ℝ ∞ u := hg.smooth.sub contDiff_id
  have hd (z : E) : ‖fderiv ℝ u z‖ ≤ b/4 := by
    rw [← norm_iteratedFDeriv_one]
    exact hg.forward_size z 1 (by omega)
  have hdif := (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hu.differentiable (by simp) z) (fun z _ => hd z) (mem_univ y) (mem_univ x)
  have e : g x - g y = (u x - u y) + (x - y) := by
    simp only [u, Pi.sub_apply, id_eq]
    abel
  rw [dist_eq_norm, dist_eq_norm, e]
  exact (norm_add_le _ _).trans ((add_le_add_left hdif _).trans
    (by nlinarith [norm_nonneg (x-y)]))

variable [FiniteDimensional ℝ E]

/-- One uniform cutoff for the inverse Jacobian bound, independent of r. -/
theorem jacobian_threshold (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r : ℕ} {b : ℝ} {g : E ≃ₜ E}, Good r b g → b ≤ δ →
      ∀ y, invHalfJac g y ≤ 2 := by
  let I := ContinuousLinearMap.id ℝ E
  have h : Continuous (fun A : E →L[ℝ] E => Real.sqrt |A.det|) :=
    Real.continuous_sqrt.comp (Continuous.abs ContinuousLinearMap.continuous_det)
  have h0 : Real.sqrt |I.det| < 2 := by
    rw [show I.det = 1 from LinearMap.det_id, abs_one, Real.sqrt_one]
    norm_num
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp (h.continuousAt.eventually (gt_mem_nhds h0))
  refine ⟨δ, hδ, ?_⟩
  intro n c f hf hc y
  have hi := hf.inverse.differentiable (by simp)
  have hn := hf.inverse_size y 1 (by omega)
  rw [norm_iteratedFDeriv_one, fderiv_sub (hi y) differentiableAt_id, fderiv_id] at hn
  exact (he (y := fderiv ℝ f.symm y) (by rw [dist_eq_norm]; exact hn.trans_lt (by linarith))).le
end Geometry

section Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {r : ℕ} {b : ℝ} {g : E ≃ₜ E}

/-- An input supported in the closed ball of radius two, in the sense of L². -/
def LocalInput (f : Lp ℝ 2 μ) : Prop :=
  ∀ᵐ x ∂μ, x ∉ closedBall (0 : E) 2 → f x = 0

/-- Inverse-projective formula on the affine chart. -/
def chartPull (M : ProjectiveParam E) (f : E → ℝ) (y : E) : ℝ :=
  (ball (0 : E) 3).indicator
    (fun t => Real.sqrt |(fderiv ℝ (projective M) t).det| * f (projective M t)) y

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem local_indicator {s : Set E} (hs : MeasurableSet s) (hf : μ s ≠ ⊤)
    (hsub : s ⊆ closedBall (0 : E) 2) : LocalInput (unitInd hs hf) := by
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hf) (c := (1 : ℝ))]
    with x hx
  intro h
  exact hx.trans (Set.indicator_of_notMem (fun he => h (hsub he)) _)

theorem cutoff_action (hg : Good r b g) (hb : b ≤ 1) {M : ProjectiveParam E}
    (he : ∀ y, ‖y‖ ≤ 3 → g.symm y = projective M y)
    {f : Lp ℝ 2 μ} (hf : LocalInput f) :
    (halfDensity μ g hg.forward_one hg.inverse_one f : E → ℝ) =ᵐ[μ] chartPull M f := by
  filter_upwards [halfDensity_ae μ g hg.forward_one hg.inverse_one f,
    pull_ae μ g hg.forward_one hf] with y hy hfy
  rw [hy, chartPull]
  by_cases h : y ∈ ball (0 : E) 3
  · have hloc : (g.symm : E → E) =ᶠ[𝓝 y] projective M :=
      (isOpen_ball.eventually_mem h).mono fun x hx => he x (mem_ball_zero_iff.mp hx).le
    rw [Set.indicator_of_mem h, invHalfJac, hloc.fderiv_eq, hloc.eq_of_nhds]
  · have ho : g.symm y ∉ closedBall (0 : E) 2 := by
      intro hx
      rw [mem_closedBall_zero_iff] at hx
      apply h
      rw [mem_ball_zero_iff]
      exact (norm_le_norm_sub_add y (g.symm y)).trans_lt (by
        rw [norm_sub_rev]
        linarith [hg.inverse_moves y])
    rw [Set.indicator_of_notMem h, hfy ho, mul_zero]
end Chart


def Distribution.relabel {G H : Type*} (p : Distribution G) (f : p.ι → H) :
    Distribution H where
  ι := p.ι
  actor := f
  w := p.w
  nonneg := p.nonneg
  mass := p.mass

section EquationFour
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The operator identity on the supported inputs, in application form. -/
def LocalAverage (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℕ} {b : ℝ}
    (p : Distribution (E ≃ₜ E)) (hg : ∀ i, Good r b (p.actor i))
    (R K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ z : Lp ℝ 2 μ, LocalInput z →
    (∑ i, p.w i • halfDensity μ (p.actor i) (hg i).forward_one (hg i).inverse_one z) =
      R z + K z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Good.mono {r : ℕ} {a b : ℝ} {g : E ≃ₜ E} (h : Good r a g) (hab : a ≤ b) :
    Good r b g := by
  have hq : a/4 ≤ b/4 := by linarith
  exact ⟨h.smooth, h.inverse, h.outside, fun x => (h.forward_size x).mono le_rfl hq,
    fun x => (h.inverse_size x).mono le_rfl hq⟩

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {π : G →* (H →L[ℝ] H)}

/-- Local coordinate data for the projective half-density representation.
The matrix is for the inverse motion. The operator formula is only required near
the identity, for inputs supported in B₂. No rank or spectral estimate is
included. -/
structure AffineChart (μ : Measure E) (π : G →* (H →L[ℝ] H)) where
  matrix : G → ProjectiveParam E
  near : Tendsto matrix (𝓝 1) (𝓝 1)
  into : Lp ℝ 2 μ →L[ℝ] H
  out : H →L[ℝ] Lp ℝ 2 μ
  into_bound : ‖into‖ ≤ 1
  out_bound : ‖out‖ ≤ 1
  formula : ∀ᶠ a in 𝓝 (1 : G), ∀ f : Lp ℝ 2 μ, LocalInput f →
    (out (π a (into f)) : E → ℝ) =ᵐ[μ] chartPull (matrix a) f

/-- Equation (4) including the sizes, supports, normalization, local cutoff
and exceptional finite rank. -/
theorem AffineChart.equation_four (X : AffineChart μ π) (hgap : BISGInput π)
    (r : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ (p : Distribution (E ≃ₜ E)) (hg : ∀ i, Good r b (p.actor i))
      (R K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ), LocalAverage μ p hg R K ∧
      ‖R‖ ≤ b ∧ HasFiniteRank K := by
  have hv : ∀ᶠ a in 𝓝 (1 : G), ∃ g : E ≃ₜ E, Good r (min b 1) g ∧
      ∀ y, ‖y‖ ≤ 3 → g.symm y = projective (X.matrix a) y :=
    X.near.eventually (projective_cutoff r (lt_min hb zero_lt_one))
  obtain ⟨q, R, K, hq, he, hR, hK⟩ := hgap.chart (hv.and X.formula) hb
    X.out X.into X.out_bound X.into_bound
  choose g hg ha using fun i => (hq i).1
  let p := q.relabel g
  have hs : ∀ i, Good r b (p.actor i) := fun i => (hg i).mono (min_le_left b 1)
  refine ⟨p, hs, R, K, ?_, hR, hK⟩
  intro z hz
  have hx := DFunLike.congr_fun he z
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, add_apply] at hx
  refine Eq.trans ?_ hx
  refine Finset.sum_congr rfl ?_
  intro i _
  have hui : halfDensity μ (g i) (hg i).forward_one (hg i).inverse_one z =
      X.out (π (q.actor i) (X.into z)) :=
    Lp.ext ((cutoff_action (hg i) (min_le_right _ _) (ha i) hz).trans ((hq i).2 z hz).symm)
  exact congrArg (fun v : Lp ℝ 2 μ => q.w i • v) hui
end EquationFour

end Critical.Spectral

