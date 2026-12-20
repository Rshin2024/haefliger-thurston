import Pair.Profile
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Restricting a weighted action to an invariant conull carrier

All measure identities on the ambient space pass to the carrier via its
measure-preserving inclusion. Measurability of a predicate imposed almost
everywhere is unnecessary: first cover its exceptional set by a measurable
null set and then remove all the translates. -/
noncomputable section
namespace HTPair.R
open MeasureTheory Filter
open scoped ENNReal

variable {G Y : Type} [MeasurableSpace Y] {μ : Measure Y} {T : G → Y → Y}

/-- A measurable full-measure set stable under every transformation. -/
structure Conull (μ : Measure Y) (T : G → Y → Y) where
  S : Set Y
  measurable : MeasurableSet S
  full : ∀ᵐ y ∂μ, y ∈ S
  inv : ∀ g y, y ∈ S → T g y ∈ S

namespace Conull

variable (C : Conull μ T)

def measure : Measure C.S := μ.comap Subtype.val

instance [IsFiniteMeasure μ] : IsFiniteMeasure C.measure := by
  unfold measure
  infer_instance

def act (g : G) (y : C.S) : C.S := ⟨T g y.val, C.inv g y.val y.property⟩

@[simp] theorem act_val (g : G) (y : C.S) : (C.act g y).val = T g y.val := rfl

theorem act_meas (hT : ∀ g, Measurable (T g)) (g : G) : Measurable (C.act g) :=
  ((hT g).comp measurable_subtype_coe).subtype_mk

theorem inclusion : MeasurePreserving (Subtype.val : C.S → Y) C.measure μ where
  measurable := measurable_subtype_coe
  map_eq := (map_comap_subtype_coe C.measurable μ).trans
    (Measure.restrict_eq_self_of_ae_mem C.full)

theorem integrable {f : Y → ℝ} (hf : Integrable f μ) :
    Integrable (fun y : C.S => f y.val) C.measure :=
  C.inclusion.integrable_comp_of_integrable hf

/-- No measurability assumption on the test set is required. -/
theorem mass (A : Set Y) : C.measure {y : C.S | y.val ∈ A} = μ A := by
  change (μ.comap (Subtype.val : C.S → Y)) (Subtype.val ⁻¹' A) = μ A
  rw [comap_subtype_coe_apply C.measurable, Set.image_preimage_eq_inter_range,
    Subtype.range_val, Set.inter_comm]
  exact Measure.measure_inter_eq_of_ae C.full

theorem level_pos {b : Y → ℝ} {c : ℝ} (hb : 0 < μ {y | c ≤ b y}) :
    0 < C.measure {y : C.S | c ≤ b y.val} :=
  hb.trans_eq (C.mass {y | c ≤ b y}).symm

/-- Extend a measurable test from the carrier. The restriction of each
translated test is then exactly its translate by the restricted action. -/
theorem change {J : G → Y → ℝ} (hT : ∀ g, Measurable (T g))
    (hJ : ∀ g, Measurable (J g))
    (hchange : ∀ g (f : Y → ℝ≥0∞), Measurable f →
      (∫⁻ y, ENNReal.ofReal (J g y) * f (T g y) ∂μ) = ∫⁻ y, f y ∂μ)
    (g : G) (f : C.S → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, ENNReal.ofReal (J g y.val) * f (C.act g y) ∂C.measure) =
      ∫⁻ y, f y ∂C.measure := by
  obtain ⟨F, hF, he⟩ := (MeasurableEmbedding.subtype_coe C.measurable
    ).exists_measurable_extend hf (fun _ => ⟨0⟩)
  rw [← he]
  exact (C.inclusion.lintegral_comp
    ((hJ g).ennreal_ofReal.mul (hF.comp (hT g)))).trans
      ((hchange g F hF).trans (C.inclusion.lintegral_comp hF).symm)

/-- The covector variable is unchanged by restriction of the base. -/
theorem prod_inclusion [IsFiniteMeasure μ] (d : Shape) :
    MeasurePreserving (Prod.map Subtype.val id : C.S × Freq d → Y × Freq d)
      (C.measure.prod (law d)) (μ.prod (law d)) :=
  C.inclusion.prod (MeasurePreserving.id _)

theorem prod_ae [IsFiniteMeasure μ] {d : Shape} {P : Y × Freq d → Prop}
    (hP : ∀ᵐ z ∂μ.prod (law d), P z) :
    ∀ᵐ z ∂C.measure.prod (law d), P (z.1.val, z.2) :=
  (C.prod_inclusion d).quasiMeasurePreserving.ae hP

theorem prod_integrable [IsFiniteMeasure μ] {d : Shape} {f : Y × Freq d → ℝ}
    (hf : Integrable f (μ.prod (law d))) :
    Integrable (fun z : C.S × Freq d => f (z.1.val, z.2)) (C.measure.prod (law d)) :=
  (C.prod_inclusion d).integrable_comp_of_integrable hf

end Conull

/-- A positive density and the weighted change of variables imply
nonsingularity for all almost everywhere assertions. -/
theorem ae_pullback {t : Y → Y} {j : Y → ℝ} {P : Y → Prop}
    (ht : Measurable t) (hj : Measurable j) (hpos : ∀ᵐ y ∂μ, 0 < j y)
    (hchange : ∀ f : Y → ℝ≥0∞, Measurable f →
      (∫⁻ y, ENNReal.ofReal (j y) * f (t y) ∂μ) = ∫⁻ y, f y ∂μ)
    (hP : ∀ᵐ y ∂μ, P y) : ∀ᵐ y ∂μ, P (t y) := by
  obtain ⟨N, hsub, hN, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hf : Measurable (N.indicator (1 : Y → ℝ≥0∞)) := measurable_one.indicator hN
  have he := (lintegral_eq_zero_iff (hj.ennreal_ofReal.mul (hf.comp ht))).mp
    ((hchange _ hf).trans ((lintegral_indicator_one hN).trans hz))
  filter_upwards [hpos, he] with y hp hy
  by_contra h
  have hm : t y ∈ N := hsub h
  change ENNReal.ofReal (j y) * N.indicator (1 : Y → ℝ≥0∞) (t y) = 0 at hy
  rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one] at hy
  exact (ENNReal.ofReal_pos.mpr hp).ne' hy

/-- Intersect all translates of a measurable set of full measure.
The resulting carrier satisfies the prescribed predicate everywhere. -/
theorem exists_conull [Group G] [Countable G] {J : G → Y → ℝ} {P : Y → Prop}
    (hone : ∀ y, T 1 y = y) (hmul : ∀ g h y, T (g*h) y = T g (T h y))
    (hT : ∀ g, Measurable (T g)) (hJ : ∀ g, Measurable (J g))
    (hpos : ∀ g, ∀ᵐ y ∂μ, 0 < J g y)
    (hchange : ∀ g (f : Y → ℝ≥0∞), Measurable f →
      (∫⁻ y, ENNReal.ofReal (J g y) * f (T g y) ∂μ) = ∫⁻ y, f y ∂μ)
    (hP : ∀ᵐ y ∂μ, P y) : ∃ C : Conull μ T, ∀ y : C.S, P y.val := by
  obtain ⟨N, hsub, hN, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  let S := ⋂ g : G, T g ⁻¹' Nᶜ
  have hm : MeasurableSet S := MeasurableSet.iInter fun g => (hT g) hN.compl
  have hf : ∀ᵐ y ∂μ, y ∈ S := by
    simp only [S, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
    exact ae_all_iff.mpr fun g =>
      ae_pullback (hT g) (hJ g) (hpos g) (hchange g) (measure_eq_zero_iff_ae_notMem.mp hz)
  have hi (g : G) (y : Y) (hy : y ∈ S) : T g y ∈ S := by
    apply Set.mem_iInter.mpr
    intro a
    change T a (T g y) ∈ Nᶜ
    rw [← hmul]
    exact Set.mem_iInter.mp hy (a*g)
  refine ⟨⟨S, hm, hf, hi⟩, ?_⟩
  intro y
  have he : T 1 y.val ∉ N := Set.mem_iInter.mp y.property 1
  rw [hone] at he
  exact by_contra fun h => he (hsub h)

end HTPair.R
