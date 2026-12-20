import FiniteCritical.SpectralProjective

/-! Restriction from the complex half-density action to its real form. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace Critical.Spectral
namespace ComplexForm
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

def embed (μ : Measure α) : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  Complex.ofRealCLM.compLpL 2 μ
def rePart (μ : Measure α) : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  Complex.reCLM.compLpL 2 μ
def imPart (μ : Measure α) : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  Complex.imCLM.compLpL 2 μ

theorem embed_ae (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, embed μ f x = (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

theorem rePart_ae (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, rePart μ f x = (f x).re :=
  Complex.reCLM.coeFn_compLpL f

theorem imPart_ae (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, imPart μ f x = (f x).im :=
  Complex.imCLM.coeFn_compLpL f

theorem embed_norm (f : Lp ℝ 2 μ) : ‖embed μ f‖ = ‖f‖ := by
  have hi : ⟪embed μ f, embed μ f⟫_ℂ = (⟪f, f⟫_ℝ : ℂ) := by
    rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [embed_ae f] with x hx
    rw [hx, RCLike.inner_apply, Real.inner_apply]
    simp
  rw [inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq] at hi
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact hi

theorem re_inner (f : Lp ℝ 2 μ) (g : Lp ℂ 2 μ) :
    (⟪embed μ f, g⟫_ℂ).re = ⟪f, rePart μ g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have h := integral_re (L2.integrable_inner (𝕜 := ℂ) (embed μ f) g)
  refine h.symm.trans ?_
  apply integral_congr_ae
  filter_upwards [embed_ae f, rePart_ae g] with x hx hx'
  simp [hx, hx', RCLike.inner_apply, mul_comm]

theorem im_inner (f : Lp ℝ 2 μ) (g : Lp ℂ 2 μ) :
    (⟪embed μ f, g⟫_ℂ).im = ⟪f, imPart μ g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have h := integral_im (L2.integrable_inner (𝕜 := ℂ) (embed μ f) g)
  refine h.symm.trans ?_
  apply integral_congr_ae
  filter_upwards [embed_ae f, imPart_ae g] with x hx hx'
  simp [hx, hx', RCLike.inner_apply, mul_comm]

theorem re_embed (f : Lp ℝ 2 μ) : rePart μ (embed μ f) = f := by
  apply Lp.ext
  filter_upwards [embed_ae f, rePart_ae (embed μ f)] with x hx hx'
  simp [hx, hx']

theorem im_embed (f : Lp ℝ 2 μ) : imPart μ (embed μ f) = 0 := by
  apply Lp.ext
  filter_upwards [embed_ae f, imPart_ae (embed μ f), Lp.coeFn_zero ℝ 2 μ] with x hx hx' hz
  exact (show imPart μ (embed μ f) x = 0 by rw [hx', hx]; rfl).trans hz.symm


/-- The real and imaginary parts of a spanning set are sufficient real tests.
No invariance under complex conjugation of the original exceptional space is used. -/
theorem real_exception (V : Submodule ℂ (Lp ℂ 2 μ)) (hv : FiniteDimensional ℂ V) :
    ∃ W : Submodule ℝ (Lp ℝ 2 μ), FiniteDimensional ℝ W ∧
      ∀ f ∈ Wᗮ, embed μ f ∈ Vᗮ := by
  let W := V.restrictScalars ℝ
  have hw : FiniteDimensional ℝ W := FiniteDimensional.trans ℝ ℂ V
  let wr := W.map (rePart μ).toLinearMap
  let wi := W.map (imPart μ).toLinearMap
  have hr : FiniteDimensional ℝ wr := Module.Finite.map _ _
  have hi : FiniteDimensional ℝ wi := Module.Finite.map _ _
  refine ⟨wr ⊔ wi, inferInstance, ?_⟩
  intro f hf
  have ho := ((wr ⊔ wi).mem_orthogonal' _).mp hf
  apply (V.mem_orthogonal' _).mpr
  intro g hg
  apply Complex.ext
  · rw [re_inner]
    exact ho (rePart μ g) <| Submodule.mem_sup_left (show rePart μ g ∈ wr from ⟨_, hg, rfl⟩)
  · rw [im_inner]
    exact ho (imPart μ g) <| Submodule.mem_sup_right (show imPart μ g ∈ wi from ⟨_, hg, rfl⟩)


end ComplexForm

namespace MatGroup
open ComplexForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The complex matrix action is the complexification of the real operator. -/
def complexAction (A : MatGroup E) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  embed μ (representation μ A (rePart μ f)) +
    Complex.I • embed μ (representation μ A (imPart μ f))

theorem complexAction_embed (A : MatGroup E) (f : Lp ℝ 2 μ) :
    complexAction μ A (embed μ f) = embed μ (representation μ A f) := by
  simp [complexAction, re_embed, im_embed]

/-- The precise Radon–Nikodym formula, including its choice of inverse. -/
theorem complexAction_spec (A : MatGroup E) (f : Lp ℂ 2 μ) :
    ∀ᵐ y ∂μ, complexAction μ A f y =
      (halfJac A⁻¹ y : ℂ) * f (act A⁻¹ y) := by
  let u := representation μ A (rePart μ f)
  let v := representation μ A (imPart μ f)
  filter_upwards [Lp.coeFn_add (embed μ u) (Complex.I • embed μ v),
    Lp.coeFn_smul Complex.I (embed μ v), embed_ae u, embed_ae v,
    representation_spec μ A (rePart μ f), representation_spec μ A (imPart μ f),
    act_ae μ A⁻¹ (rePart_ae f), act_ae μ A⁻¹ (imPart_ae f)] with y hs hm hu hv hr hi hfr hfi
  change u y = _ at hr
  change v y = _ at hi
  change (embed μ u + Complex.I • embed μ v : Lp ℂ 2 μ) y = _
  rw [hs, Pi.add_apply, hm, Pi.smul_apply, smul_eq_mul, hu, hv, hr, hi, pull, pull,
    hfr, hfi, Complex.ofReal_mul, Complex.ofReal_mul]
  conv_rhs => arg 2; rw [← Complex.re_add_im (f (act A⁻¹ y))]
  ring

/-- The symmetric probability in Corollary C as a sum over the original set. -/
def complexMean (T : Finset (MatGroup E)) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (2 * T.card : ℝ)⁻¹ • ∑ A ∈ T, (complexAction μ A f + complexAction μ A⁻¹ f)

end MatGroup

section Enumeration
variable {G : Type*} [Group G] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def enumerate (T : Finset G) (i : Fin T.card) : G := T.equivFin.symm i

omit [Group G] in
theorem enumerate_mem (T : Finset G) (i : Fin T.card) : enumerate T i ∈ T :=
  (T.equivFin.symm i).property

omit [Group G] [InnerProductSpace ℝ H] in
theorem sum_enumerate (T : Finset G) (f : G → H) :
    ∑ i, f (enumerate T i) = ∑ x ∈ T, f x := by
  exact (T.equivFin.symm.sum_comp (fun a : T => f a)).trans (Finset.sum_attach T f)

theorem symmetric_average_apply (π : G →* (H →L[ℝ] H)) (T : Finset G)
    (hT : T.Nonempty) (f : H) :
    Distribution.average π (Distribution.symmetric (Finset.card_pos.mpr hT) (enumerate T)) f =
      (2 * T.card : ℝ)⁻¹ • ∑ A ∈ T, (π A f + π A⁻¹ f) := by
  rw [Distribution.average, sum_apply]
  change (∑ z : Fin T.card × Bool, (((T.card * 2 : ℝ)⁻¹) • π
    (if z.2 then enumerate T z.1 else (enumerate T z.1)⁻¹)) f) = _
  rw [Fintype.sum_prod_type, ← sum_enumerate T (fun A => π A f + π A⁻¹ f),
    mul_comm (2 : ℝ), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [smul_apply, smul_add]
end Enumeration


namespace MatGroup
open ComplexForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem complexMean_embed (T : Finset (MatGroup E)) (hT : T.Nonempty) (f : Lp ℝ 2 μ) :
    complexMean μ T (embed μ f) =
      embed μ (Distribution.average (representation μ)
        (Distribution.symmetric (Finset.card_pos.mpr hT) (enumerate T)) f) := by
  rw [symmetric_average_apply _ _ hT]
  simp only [complexMean, map_smul, map_sum, map_add, complexAction_embed]

/-- The sole analytic input in the complex version of the spectral step.
This is the conclusion of Corollary C in the affine chart, allowing any
representatives of the selected projective motions sufficiently close to 1.
Strict inequality is required only for nonzero functions. -/
def ComplexGap : Prop :=
  ∀ U ∈ 𝓝 (1 : MatGroup E), ∃ T : Finset (MatGroup E),
    T.Nonempty ∧ (∀ A ∈ T, A ∈ U) ∧
    ∃ V : Submodule ℂ (Lp ℂ 2 μ), FiniteDimensional ℂ V ∧
      ∀ f ∈ Vᗮ, f ≠ 0 → ‖complexMean μ T f‖ < (1/2) * ‖f‖

/-- Complex restricted gap on the projective representation yields the
real restricted gap with the same finite symmetric probability. -/
theorem gap_of_complex (h : ComplexGap μ) : BISGInput (representation μ) := by
  intro U hU
  obtain ⟨T, hT, ht, V, hV, hg⟩ := h U hU
  obtain ⟨W, hw, he⟩ := real_exception V hV
  refine ⟨T.card, Finset.card_pos.mpr hT, enumerate T, fun i => ht _ (enumerate_mem T i),
    W, hw, ?_⟩
  intro f hf
  by_cases hz : f = 0
  · simp [hz]
  · have hn : embed μ f ≠ 0 := fun heq => hz (by
      rw [← re_embed f, heq, map_zero])
    have hb := hg _ (he f hf) hn
    rw [complexMean_embed μ T hT f, embed_norm, embed_norm] at hb
    exact hb.le

end MatGroup
end Critical.Spectral

