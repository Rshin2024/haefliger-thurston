import Pair.RGatherLaws
import Pair.RConull

/-! Simultaneous validity of the countable spatial equations on a single
invariant conull set. The matrix bounds are chosen on the original space. -/
noncomputable section
namespace HTPair.R
open MeasureTheory Filter

variable {d : Shape} {G Y : Type} [Group G] [Countable G]
    [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure Y}

namespace World

/-- Choose the bound for each group element before intersecting the
countably many full-measure sets. -/
theorem gather_ae (W : World d G Y μ) :
    ∃ L : G → ℝ, (∀ g, 0 < L g) ∧ ∀ᵐ y ∂μ, Laws W L y := by
  choose L hL hbound using W.A_bound
  refine ⟨L, hL, ?_⟩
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
  filter_upwards [hp, hmul, W.A_one, hb, W.tie_equiv, hl, hs, ht, ha]
    with y pos mul one bound equiv left shift tieT tieA
  exact ⟨pos, mul, one, bound, equiv, left, shift, fun {a b} => tieT a b,
    fun {a b} => tieA a b⟩

/-- On the invariant carrier the same bounds and identities hold everywhere. -/
theorem gather [BorelSpace Y] (W : World d G Y μ) :
    ∃ (L : G → ℝ) (C : Conull μ W.T),
      (∀ g, 0 < L g) ∧ ∀ y : C.S, Laws W L y.val := by
  obtain ⟨L, hL, h⟩ := W.gather_ae
  obtain ⟨C, hc⟩ := exists_conull (J := fun g y => (W.A g y).det)
    W.T_one W.T_mul (fun g => (W.T_cont g).measurable)
    (fun g => (ContinuousLinearMap.continuous_det.comp (W.A_cont g)).measurable)
    W.A_pos W.change h
  exact ⟨L, C, hL, hc⟩

end World
end HTPair.R
