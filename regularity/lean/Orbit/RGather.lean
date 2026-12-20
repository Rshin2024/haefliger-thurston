import Orbit.RGatherLaws
import Orbit.RConull

/-! Simultaneous validity of the countable profile equations on a single
invariant conull set. The majorants are chosen on the original space. -/
noncomputable section
namespace HTOrbit.R
open MeasureTheory Filter

variable {d : Shape} {G Y : Type} [Group G] [Countable G]
    [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} {W : World d G Y μ} {F : Fin d.p → G} {flatG : G → Prop}

namespace RData

/-- Choose a single bound for each group element and one integrable energy
majorant for each component before intersecting the full-measure sets. -/
theorem gather_ae (R : RData W F flatG) :
    ∃ (L : G → ℝ) (w : G → Fin d.p → Ind d → Y → ℝ),
      (∀ g, 0 < L g) ∧ (∀ g i j, Integrable (w g i j) μ) ∧
      ∀ᵐ y ∂μ, Laws R L w y := by
  choose L hL hbound using W.A_bound
  choose w hw henergy using R.energy
  refine ⟨L, w, hL, hw, ?_⟩
  have hp : ∀ᵐ y ∂μ, ∀ g, 0 < (W.A g y).det :=
    ae_all_iff.mpr W.A_pos
  have hmul : ∀ᵐ y ∂μ, ∀ g h, W.A (g*h) y = W.A g (W.T h y) * W.A h y :=
    ae_all_iff.mpr fun g => ae_all_iff.mpr (W.A_mul g)
  have hb : ∀ᵐ y ∂μ, ∀ g, ‖W.A g y‖ ≤ L g ∧ (W.A g y).det ≤ L g ∧
      (W.A g y).det⁻¹ ≤ L g :=
    ae_all_iff.mpr hbound
  have hl : ∀ᵐ y ∂μ, ∀ g a b, W.tie y (g*a) (g*b) ↔ W.tie y a b :=
    ae_all_iff.mpr fun g => ae_all_iff.mpr fun a => ae_all_iff.mpr (W.tie_left g a)
  have hs : ∀ᵐ y ∂μ, ∀ g a b, W.tie (W.T g y) a b ↔ W.tie y (a*g) (b*g) :=
    ae_all_iff.mpr fun g => ae_all_iff.mpr fun a => ae_all_iff.mpr (W.tie_shift g a)
  have ht : ∀ᵐ y ∂μ, ∀ a b, W.tie y a b → W.T a y = W.T b y :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr (W.tie_T a)
  have ha : ∀ᵐ y ∂μ, ∀ a b, W.tie y a b → W.A a y = W.A b y :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr (W.tie_A a)
  have hv : ∀ᵐ y ∂μ, ∀ g i a b, W.tie y a b → R.V g i y a = R.V g i y b :=
    ae_all_iff.mpr fun g => ae_all_iff.mpr fun i =>
      ae_all_iff.mpr fun a => ae_all_iff.mpr (R.V_tie g i a)
  have hm : ∀ᵐ y ∂μ, ∀ g h i a, R.V (g*h) i y a =
      R.V h i y a + pull (W.A h y) (R.V g i (W.T h y) (a*h⁻¹)) :=
    ae_all_iff.mpr fun g => ae_all_iff.mpr fun h =>
      ae_all_iff.mpr fun i => ae_all_iff.mpr (R.V_mul g h i)
  have hf : ∀ᵐ y ∂μ, ∀ g, flatG g → ∀ i a, R.V g i y a = 0 :=
    ae_all_iff.mpr fun g => ae_all_iff.mpr fun h =>
      ae_all_iff.mpr fun i => ae_all_iff.mpr (R.V_flat g h i)
  have he : ∀ᵐ y ∂μ, ∀ g i j (S : Finset G),
      (∀ a ∈ S, ∀ b ∈ S, W.tie y a b → a = b) →
        (∑ a ∈ S, (R.V g i y a j)^2) ≤ w g i j y :=
    ae_all_iff.mpr fun g => ae_all_iff.mpr fun i => ae_all_iff.mpr (henergy g i)
  have hy : ∀ᵐ y ∂μ, ∀ i j a, i = j → W.tie y a 1 →
      R.V (F i) j y a = W.weight 1 y • axis i :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (R.hit i j)
  have hn : ∀ᵐ y ∂μ, ∀ i j a, ¬ (i = j ∧ W.tie y a 1) → R.V (F i) j y a = 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (R.miss i j)
  filter_upwards [hp, hmul, W.A_one, hb, W.tie_equiv, hl, hs, ht, ha, hv, hm, hf, he, hy, hn]
    with y pos mul one bound equiv left shift tieT tieA tied cocycle vanishes energy hit miss
  exact ⟨pos, mul, one, bound, equiv, left, shift,
    fun {a b} => tieT a b, fun {a b} => tieA a b, fun g i {a b} => tied g i a b,
    cocycle, vanishes, energy, hit, miss⟩

/-- The same witnesses remain valid at all points of the invariant carrier. -/
theorem gather [BorelSpace Y] (R : RData W F flatG) :
    ∃ (L : G → ℝ) (w : G → Fin d.p → Ind d → Y → ℝ) (C : Conull μ W.T),
      (∀ g, 0 < L g) ∧ (∀ g i j, Integrable (w g i j) μ) ∧
      ∀ y : C.S, Laws R L w y.val := by
  obtain ⟨L, w, hL, hw, h⟩ := R.gather_ae
  obtain ⟨C, hc⟩ := exists_conull (J := fun g y => (W.A g y).det)
    W.T_one W.T_mul (fun g => (W.T_cont g).measurable)
    (fun g => (ContinuousLinearMap.continuous_det.comp (W.A_cont g)).measurable)
    W.A_pos W.change h
  exact ⟨L, w, C, hL, hw, hc⟩

end RData
end HTOrbit.R
