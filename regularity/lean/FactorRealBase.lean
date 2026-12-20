import FactorRealLow

/-!
# Constructing the low-order data for the nonlinear transport

The budget is the sum through order twice the starting order. A single
smallness condition on that sum produces every field of Data.Low with
constants and compact sets fixed in advance.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry.Data
open MeasureTheory Set Metric Coordinates Partitions
open scoped ContDiff

variable {I : Type*} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {a : Atlas (Space I)} {δ η ε : ℝ} {g : Space I → Space I}
  {q r : ℕ} {M U E : ℝ}

lemma order_of_sup {B : Set (Space I)} (hB : IsCompact B) (hs : ∀ x ∉ B, g x = 0)
    (h : ∀ x, ‖components I g r x‖ ≤ E) :
    orderNorm μ r g ≤ Real.sqrt (μ.real B) * E := by
  have he := (norm_nonneg _).trans (h 0)
  have hz (x : Space I) (hx : x ∉ B) : ‖components I g r x‖^2 = 0 := by
    rw [components_support hB.isClosed hs r x hx,norm_zero]
    norm_num
  apply (sq_le_sq₀ (order_nn ..) (mul_nonneg (Real.sqrt_nonneg _) he)).mp
  rw [order_sq,mul_pow,Real.sq_sqrt measureReal_nonneg,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hb : IntegrableOn (fun _ : Space I => E^2) B μ :=
    integrableOn_const hB.measure_lt_top.ne
  apply le_trans (b := ∫ _ in B, E^2 ∂μ)
  · exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      hb (Filter.Eventually.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _) (h x) 2)
  · rw [setIntegral_const,smul_eq_mul]

lemma offset_array (b : Data a δ η ε g) (i : Fin a.m) (hr : 2 ≤ r) (x : Space I) :
    components I (b.offset i) r x = components I (b.T i) r x := by
  rw [components_eq (b.offset_smooth i),components_eq (b.T_smooth i).1,
    Function.comp_apply,Function.comp_apply,b.offset_top i r hr]

lemma piece_bounds (b : Data a δ η ε g) (hq : 2 ≤ q) (hp : Pieces a q g U E)
    (i : Fin a.m) (x : Space I) :
    ‖components I (a.ψ i.val • g) 2 x‖ ≤ Real.sqrt (Fintype.card (Fin 2 → I)) * U * E ∧
    ‖components I (a.ρ i • g) 2 x‖ ≤ Real.sqrt (Fintype.card (Fin 2 → I)) * U * E := by
  rw [mul_assoc]
  exact ⟨(op_to_array ((a.ψ_contDiff i.val).smul b.smooth) 2 x).trans
      (mul_le_mul_of_nonneg_left (hp i 2 hq x).1 (Real.sqrt_nonneg _)),
    (op_to_array ((a.smooth i).smul b.smooth) 2 x).trans
      (mul_le_mul_of_nonneg_left (hp i 2 hq x).2 (Real.sqrt_nonneg _))⟩

variable [Nonempty I]

/-- Only the input budget and the first-derivative threshold remain.
There are no auxiliary transport or cutoff bounds among the hypotheses. -/
theorem real_low (a : Atlas (Space I)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {δ η ε : ℝ} {g : Space I → Space I} (b : Data a δ η ε g),
      ε ≤ 1/4 → C * budget μ (bottom I) g ≤ 1 →
      Nonempty (Low μ b a.domain a.outerDomain a.speed a.volumeCost C) := by
  obtain ⟨K,hK,hg⟩ := low_uniform μ
  obtain ⟨U,hU,hp⟩ := pieces_exist a (bottom I)
  let M := finiteLimit a U (bottom I)
  let P := Real.sqrt (Fintype.card (Fin 2 → I)) * U
  let L := finiteCost a 2 M U
  let H := finiteCost a (bottom I) M U
  let V := Real.sqrt (μ.real a.domain)
  let C := max K (max (P*K) (max (L*K) (V*H*K)))
  have h₁ : K ≤ C := le_max_left _ _
  have h₂ : P*K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : L*K ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₄ : V*H*K ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,hK.trans h₁,?_⟩
  intro δ η ε g b hε hc
  let D := budget μ (bottom I) g
  have hD : 0 ≤ D := total_nn ..
  have hK' := zero_le_one.trans hK
  have hU' := zero_le_one.trans hU
  have he : 0 ≤ K*D := mul_nonneg hK' hD
  have he' : K*D ≤ 1 := (mul_le_mul_of_nonneg_right h₁ hD).trans hc
  have h := hg g b.smooth b.g_radius_two
  have pieces := hp g b.smooth (K*D) he h
  have hq : 2 ≤ bottom I := by unfold bottom; omega
  have hpc : P*(K*D) ≤ min 1 (C*D) := by
    rw [← mul_assoc]
    have hz := mul_le_mul_of_nonneg_right h₂ hD
    exact le_min (hz.trans hc) hz
  refine ⟨⟨b.offset,hε,b.uniform_speed,b.uniform_jacobian μ,b.g_domain,b.offset_smooth,
    b.offset_vanishes,b.outer_domain,b.offset_top,?_,?_,?_,?_⟩⟩
  · intro i x
    rw [b.offset_array i le_rfl x]
    apply (b.finite_array hU' he he' hε h pieces le_rfl hq i x).trans
    change L*(K*D) ≤ min 1 (C*D)
    rw [← mul_assoc]
    have hz := mul_le_mul_of_nonneg_right h₃ hD
    exact le_min (hz.trans hc) hz
  · exact fun i x => (piece_bounds b hq pieces i x).1.trans hpc
  · exact fun i x => (piece_bounds b hq pieces i x).2.trans hpc
  · intro i
    have hall (x : Space I) : ‖components I (b.offset i) (bottom I) x‖ ≤ H * (K*D) := by
      rw [b.offset_array i hq x]
      exact b.finite_array hU' he he' hε h pieces hq le_rfl i x
    apply (order_of_sup μ a.domain_compact (b.offset_vanishes i) hall).trans
    change V * (H * (K*D)) ≤ C*D
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₄ hD

end HaefligerThurston.Factor.Geometry.Data
