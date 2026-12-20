import FiniteCritical.SpectralComplex
import FiniteCritical.SpectralEquation
import Mathlib.Topology.Algebra.Group.Quotient

/-!
The exact spectral premise on the projective special linear group.
The formulation uses complex Lebesgue half-densities in one full-measure chart.
No choice of a lift, chart contraction, or real invariant subspace is assumed.
-/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace Topology
namespace Critical.Spectral

namespace MatGroup
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem det_mul (A B : MatGroup E) :
    ((A*B : MatGroup E) : ProjectiveParam E).det =
      (A : ProjectiveParam E).det * (B : ProjectiveParam E).det :=
  LinearMap.det_comp (A : ProjectiveParam E).toLinearMap (B : ProjectiveParam E).toLinearMap

theorem det_one : ((1 : MatGroup E) : ProjectiveParam E).det = 1 :=
  LinearMap.det_id

/-- Determinant-one homogeneous matrices. -/
def special (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Subgroup (MatGroup E) where
  carrier := {A | (A : ProjectiveParam E).det = 1}
  one_mem' := det_one
  mul_mem' := by
    intro A B ha hb
    exact (det_mul A B).trans ((congrArg₂ (· * ·) ha hb).trans (one_mul 1))
  inv_mem' := by
    intro A ha
    have h := det_mul A⁻¹ A
    change (A : ProjectiveParam E).det = 1 at ha
    rw [inv_mul_cancel, det_one, ha, mul_one] at h
    exact h.symm

abbrev SL (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := ↥(special E)

def IsScalar (A : MatGroup E) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ ∀ v, (A : ProjectiveParam E) v = c • v

theorem IsScalar.inv {A : MatGroup E} (ha : IsScalar A) : IsScalar A⁻¹ := by
  obtain ⟨c, hc, he⟩ := ha
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  intro v
  have hv := he (((A⁻¹ : MatGroup E) : ProjectiveParam E) v)
  rw [← mul_apply_eq_comp, Units.mul_inv] at hv
  exact (inv_smul_smul₀ hc _).symm.trans (congrArg (fun x => c⁻¹ • x) hv.symm)

theorem IsScalar.mul {A B : MatGroup E} (ha : IsScalar A) (hb : IsScalar B) : IsScalar (A*B) := by
  obtain ⟨a, ha, ea⟩ := ha
  obtain ⟨b, hb, eb⟩ := hb
  refine ⟨a*b, mul_ne_zero ha hb, ?_⟩
  intro v
  rw [Units.val_mul, mul_apply_eq_comp, ea, eb, mul_smul]

theorem IsScalar.conj {A : MatGroup E} (ha : IsScalar A) (B : MatGroup E) :
    IsScalar (B * A * B⁻¹) := by
  obtain ⟨a, ha, ea⟩ := ha
  refine ⟨a, ha, ?_⟩
  intro v
  rw [Units.val_mul, Units.val_mul, mul_apply_eq_comp, mul_apply_eq_comp, ea, map_smul,
    ← mul_apply_eq_comp, Units.mul_inv]
  rfl

def scalarSubgroup (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Subgroup (SL E) where
  carrier := {A | IsScalar A.val}
  one_mem' := ⟨1, one_ne_zero, fun v => (one_smul ℝ v).symm⟩
  mul_mem' := fun {_ _} h k => IsScalar.mul h k
  inv_mem' := fun {_} h => IsScalar.inv h

instance : (scalarSubgroup E).Normal :=
  ⟨fun _ h g => IsScalar.conj h g.val⟩

abbrev PSL (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  SL E ⧸ scalarSubgroup E

def quotient : SL E →* PSL E := QuotientGroup.mk' (scalarSubgroup E)

theorem quotient_surj : Function.Surjective (quotient (E := E)) :=
  QuotientGroup.mk_surjective

theorem scalar_act {A : MatGroup E} (ha : IsScalar A) : act A = id := by
  obtain ⟨a, ha, ea⟩ := ha
  funext x
  rw [act, projective, ea, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_one,
    inv_smul_smul₀ ha]
  rfl


variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem scalar_rep {A : MatGroup E} (ha : IsScalar A) : representation μ A = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [representation_spec μ A f] with x hx
  rw [hx, pull, halfJac, scalar_act ha.inv, fderiv_id,
    show (ContinuousLinearMap.id ℝ E).det = 1 from LinearMap.det_id,
    abs_one, Real.sqrt_one, one_mul]
  rfl

theorem rep_eq_of_projective {A B : SL E} (he : quotient A = quotient B) :
    representation μ A.val = representation μ B.val := by
  have hs : IsScalar (A.val⁻¹ * B.val) := QuotientGroup.eq.mp he
  have hx := scalar_rep μ hs
  calc
    _ = representation μ A.val * representation μ (A.val⁻¹ * B.val) := by rw [hx, mul_one]
    _ = _ := by rw [← map_mul, mul_inv_cancel_left]

/-- Representative choices preserve the map to projective transformations. -/
def representative (a : PSL E) : SL E := (quotient_surj a).choose

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem quotient_representative (a : PSL E) : quotient (representative a) = a :=
  (quotient_surj a).choose_spec

/-- Complex quasi-regular action in the affine chart. -/
def projectiveAction (a : PSL E) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  complexAction μ (representative a).val f

theorem projectiveAction_lift (A : SL E) (f : Lp ℂ 2 μ) :
    projectiveAction μ (quotient A) f = complexAction μ A.val f := by
  unfold projectiveAction complexAction
  rw [rep_eq_of_projective μ (quotient_representative (quotient A))]

theorem projectiveAction_spec (A : SL E) (f : Lp ℂ 2 μ) :
    ∀ᵐ y ∂μ, projectiveAction μ (quotient A) f y =
      (halfJac A.val⁻¹ y : ℂ) * f (act A.val⁻¹ y) := by
  rw [projectiveAction_lift]
  exact complexAction_spec _ _ _

/-- The symmetric average indexed by a set of projective motions. -/
def projectiveMean (T : Finset (PSL E)) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (2 * T.card : ℝ)⁻¹ • ∑ a ∈ T, (projectiveAction μ a f + projectiveAction μ a⁻¹ f)

/-- The part of the conclusion of BISG, Corollary C, needed on the full
compact projective space. We forget the additional restriction that the actors
belong to a given dense countable subgroup. -/
def CorollaryC : Prop :=
  ∀ U ∈ 𝓝 (1 : PSL E), ∃ T : Finset (PSL E),
    T.Nonempty ∧ (∀ a ∈ T, a ∈ U) ∧
    ∃ V : Submodule ℂ (Lp ℂ 2 μ), FiniteDimensional ℂ V ∧
      ∀ f ∈ Vᗮ, f ≠ 0 → ‖projectiveMean μ T f‖ < (1/2) * ‖f‖

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem lift_near {U : Set (MatGroup E)} (hu : U ∈ 𝓝 1) :
    ∃ (V : Set (PSL E)) (l : PSL E → SL E), V ∈ 𝓝 1 ∧
      (∀ a, quotient (l a) = a) ∧ ∀ a ∈ V, (l a).val ∈ U := by
  let W : Set (SL E) := Subtype.val ⁻¹' U
  have hw : W ∈ 𝓝 (1 : SL E) := continuous_subtype_val.continuousAt.preimage_mem_nhds hu
  let V := quotient '' W
  have hv : V ∈ 𝓝 (1 : PSL E) :=
    QuotientGroup.isOpenMap_coe.image_mem_nhds hw
  have hs (a : PSL E) : ∃ A : SL E, quotient A = a ∧ (a ∈ V → A.val ∈ U) := by
    by_cases ha : a ∈ V
    · obtain ⟨A, hA, hqa⟩ := ha
      exact ⟨A, hqa, fun _ => hA⟩
    · exact ⟨_, quotient_representative a, fun h => (ha h).elim⟩
  choose l hl hmem using hs
  exact ⟨V, l, hv, hl, hmem⟩


/-- Pick a lift of each element of the finite set inside the desired matrix
neighborhood, preserving the cardinality and both halves of the symmetric sum. -/
theorem matrix_gap (h : CorollaryC μ) : ComplexGap μ := by
  intro U hu
  obtain ⟨V, l, hv, hl, hm⟩ := lift_near hu
  obtain ⟨T, hT, ht, W, hw, hgap⟩ := h V hv
  let e : PSL E ↪ MatGroup E :=
    ⟨fun a => (l a).val, fun a b h =>
      (hl a).symm.trans ((congrArg quotient (Subtype.ext h)).trans (hl b))⟩
  refine ⟨T.map e, hT.map, ?_, W, hw, ?_⟩
  · intro A ha
    obtain ⟨a, haT, rfl⟩ := Finset.mem_map.mp ha
    exact hm a (ht a haT)
  · intro f hf hn
    have he : complexMean μ (T.map e) f = projectiveMean μ T f := by
      rw [complexMean, projectiveMean, Finset.card_map, Finset.sum_map]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      have hp : complexAction μ (e a) f = projectiveAction μ a f :=
        (projectiveAction_lift μ (l a) f).symm.trans (by rw [hl])
      have hq : complexAction μ (e a)⁻¹ f = projectiveAction μ a⁻¹ f :=
        (projectiveAction_lift μ (l a)⁻¹ f).symm.trans (by rw [map_inv, hl])
      exact congrArg₂ (· + ·) hp hq
    rw [he]
    exact hgap f hf hn

theorem real_gap (h : CorollaryC μ) : BISGInput (representation μ) :=
  gap_of_complex μ (matrix_gap μ h)

/-- Equations (4) and (5), starting just from the explicit restricted spectral
gap premise on the projective special linear group. -/
theorem equations_four_five (h : CorollaryC μ)
    (r : ℕ) {L t : ℝ} (ht : 0 < t) (hL : 1 < L) :
    ∃ (b : ℝ) (p : Distribution (E ≃ₜ E)) (hg : ∀ i, Good r b (p.actor i))
      (R K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (v : ℝ), 0 < b ∧ b ≤ t ∧ b ≤ 1/32 ∧
      LocalAverage μ p hg R K ∧ ‖R‖ ≤ b ∧ HasFiniteRank K ∧ 0 < v ∧
      ∀ s : Set E, s ⊆ Metric.closedBall 0 2 → μ.real s ≤ v →
        L * μ.real s ≤ μ.real (⋃ i, p.actor i '' s) :=
  (affineChart μ).equations_four_five (real_gap μ h) r ht hL

end MatGroup
end Critical.Spectral

