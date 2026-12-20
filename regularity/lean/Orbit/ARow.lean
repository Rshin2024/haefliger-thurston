import Orbit.AEval
import Orbit.AGram
import Orbit.ARieszSingle
import Orbit.ATied

/-! Riesz coefficients of a single scalar signal and a fixed color.
The tests may be varied separately at all labels in any finite set. -/
noncomputable section
namespace HTOrbit
open MeasureTheory Filter
open scoped Topology

variable {d : Shape} {G Y : Type}
  [TopologicalSpace Y] [MeasurableSpace Y]
  {μ : Measure Y} {tie : Y → G → G → Prop}
  {u : Ultrafilter ℕ} {U : G → C(Y,ℝ) → Weight d} {D : Weight d}

/-- Limiting Gram form on two labels. -/
lemma ATest.cross (h : ATest μ tie u U) (a b : G) (W V : C(Y, ℝ)) :
    AEval u (U a W) (U b V) = ∫ y, h.weight a y * h.tag a b y * W y * V y ∂μ :=
  tendsto_nhds_unique (AE_lim u (h.stable a W) (h.stable b V)) (h.gram a b W V)

private def scalarObs (h : ATest μ tie u U) (hD : signal D) (a : G) :
    C(Y,ℝ) →ₗ[ℝ] ℝ where
  toFun W := AEval u (U a W) D
  map_add' W V := by rw [h.add, AE_add u (h.stable a W) (h.stable a V) hD]
  map_smul' r W := by
    rw [h.smul, AE_smul u (h.stable a W) hD r]
    rfl

variable [CompactSpace Y] [BorelSpace Y] [IsFiniteMeasure μ]

/-- Each label separately defines a bounded functional on the continuous tests. -/
theorem A_row (h : ATest μ tie u U) (hD : signal D) :
    ∃ V : G → Y → ℝ, (∀ a, Measurable (V a)) ∧ (∀ a, MemLp (V a) 2 μ) ∧
      ∀ a (W : C(Y,ℝ)), (∫ y, V a y * W y ∂μ) = AEval u (U a W) D := by
  obtain ⟨B,hb,hw⟩ := h.bound
  have each (a : G) : ∃ v : Y → ℝ, Measurable v ∧ MemLp v 2 μ ∧
      ∀ W : C(Y,ℝ), (∫ y, v y * W y ∂μ) = AEval u (U a W) D := by
    apply A_riesz_single (scalarObs h hD a) (mul_nonneg hb (AE_nonneg u hD))
    intro W
    refine (AE_cauchy u (h.stable a W) hD).trans ?_
    rw [h.cross]
    refine (mul_le_mul_of_nonneg_right (A_diag h hb hw a W) (AE_nonneg u hD)).trans_eq ?_
    ac_rfl
  choose V hm hv hp using each
  exact ⟨V, hm, hv, hp⟩

variable [T2Space Y] [SecondCountableTopology Y]

/-- On a tied set the corresponding masked difference has zero seminorm.
The two Riesz functions therefore agree there almost everywhere. -/
theorem A_row_identify (h : ATest μ tie u U) (hD : signal D)
    (V : G → Y → ℝ) (hv : ∀ a, MemLp (V a) 2 μ)
    (hp : ∀ a (W : C(Y,ℝ)), (∫ y, V a y * W y ∂μ) = AEval u (U a W) D) :
    ∀ a b, ∀ᵐ y ∂μ, tie y a b → V a y = V b y := by
  apply A_row_tied h V hv
  intro a b W
  let M := h.tag a b * W
  have ha := h.stable a M
  have hb := h.stable b M
  have aux (c : G) : AEval u (U c M) (U a M - U b M) = 0 := by
    rw [AE_symm, AE_sub u ha hb (h.stable c M), AE_symm u (U a M) (U c M),
      AE_symm u (U b M) (U c M), h.cross, h.cross]
    exact sub_eq_zero.mpr (A_tag_gram h a b c W)
  have hz := AE_cauchy u (ha.sub hb) hD
  rw [AE_sub u ha hb (ha.sub hb), aux a, aux b, sub_zero, zero_mul,
    AE_sub u ha hb hD] at hz
  rw [hp a M, hp b M]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))

end HTOrbit
