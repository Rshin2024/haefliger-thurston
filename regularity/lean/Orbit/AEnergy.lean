import Orbit.ARow
import Orbit.AFirst
import Orbit.ABessel
import Orbit.AEEnvelope
import Orbit.ATransport

/-! The row estimate uses all first representatives at once. Finite sums of
their weighted probes have vanishing cross terms in the limiting Gram form. -/
noncomputable section
namespace HTOrbit
open MeasureTheory Filter
open scoped Topology

variable {d : Shape} {G Y : Type}
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasure μ] {tie : Y → G → G → Prop}
  {u : Ultrafilter ℕ} {U : G → C(Y,ℝ) → Weight d} {D : Weight d}

private theorem masked_norm (h : ATest μ tie u U)
    {B : ℝ} (hb : 0 ≤ B) (hw : ∀ a, ∀ᵐ y ∂μ, h.weight a y ≤ B)
    (F : G → C(Y,ℝ))
    (hf : ∀ᵐ y ∂μ, (∀ a, F a y = 0 ∨ F a y = 1) ∧
      (∀ a b, tie y a b → F a y ≠ 0 → F b y ≠ 0 → a = b) ∧
      (∀ a, ∃ b, tie y a b ∧ F b y = 1))
    (S : Finset G) (W : G → C(Y,ℝ)) :
    AEval u (∑ a ∈ S, U a (F a * W a)) (∑ a ∈ S, U a (F a * W a)) ≤
      B * (∑ a ∈ S, ∫ y, (W a y)^2 ∂μ) := by
  have ht (a : G) := h.stable a (F a * W a)
  rw [AE_sum u ht S (AE_signal_sum ht S)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (A_masked h hb hw F hf S W)
  intro a _
  rw [AE_symm, AE_sum u ht S (ht a)]
  exact Finset.sum_congr rfl fun b _ =>
    (AE_symm _ _ _).trans (h.cross a b (F a * W a) (F b * W b))

variable [T2Space Y] [SecondCountableTopology Y]

/-- All finite choices of pairwise untied labels obey the same integrable
bound on the squared coefficients. -/
theorem A_energy [Countable G] (h : ATest μ tie u U) (hD : signal D)
    (V : G → Y → ℝ) (hv : ∀ a, MemLp (V a) 2 μ)
    (hp : ∀ a (W : C(Y,ℝ)), (∫ y, V a y * W y ∂μ) = AEval u (U a W) D)
    (ht : ∀ a b, ∀ᵐ y ∂μ, tie y a b → V a y = V b y) :
    ∃ w : Y → ℝ, Integrable w μ ∧ ∀ᵐ y ∂μ, ∀ S : Finset G,
      (∀ a ∈ S, ∀ b ∈ S, tie y a b → a = b) → (∑ a ∈ S, (V a y)^2) ≤ w y := by
  obtain ⟨F,hf⟩ := A_first h
  obtain ⟨B,hb,hw⟩ := h.bound
  let v := fun a y => F a y * V a y
  have hmem (a : G) : MemLp (v a) 2 μ := by
    apply (hv a).of_le ((F a).continuous.aestronglyMeasurable.mul (hv a).aestronglyMeasurable)
    filter_upwards [hf] with y hy
    change ‖F a y * V a y‖ ≤ ‖V a y‖
    rcases hy.1 a with hz | ho
    · rw [hz,zero_mul,norm_zero]
      exact norm_nonneg _
    · rw [ho,one_mul]
  have hC := mul_nonneg hb (AE_nonneg u hD)
  have hsum (S : Finset G) : (∑ a ∈ S, ∫ y, (v a y)^2 ∂μ) ≤ B * AEval u D D := by
    apply A_bessel hC v hmem S
    intro W
    have hu (a : G) := h.stable a (F a * W a)
    have hl (a : G) : (∫ y, v a y * W a y ∂μ) = AEval u (U a (F a * W a)) D := by
      rw [← hp]
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      change F a y * V a y * W a y = V a y * (F a y * W a y)
      ac_rfl
    simp_rw [hl]
    rw [← AE_sum u hu S hD]
    refine (AE_cauchy u (AE_signal_sum hu S) hD).trans ?_
    refine (mul_le_mul_of_nonneg_right (masked_norm h hb hw F hf S W)
      (AE_nonneg u hD)).trans_eq ?_
    ac_rfl
  obtain ⟨w,hi,hrow⟩ := A_envelope hmem hC hsum
  have ht' : ∀ᵐ y ∂μ, ∀ a b, tie y a b → V a y = V b y :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr (ht a)
  refine ⟨w, hi, ?_⟩
  filter_upwards [h.equiv, hf, ht', hrow] with y he hy hy' hwy
  exact A_transport he (fun a => V a y) (fun a => F a y) hy' hy.2.2 hwy

end HTOrbit
