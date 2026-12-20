import Orbit.REmpDefs
import Orbit.ASignal
import Orbit.ADotLimit
import Orbit.CSignal
import Orbit.CChain
import Orbit.LChange

/-! Exact cocycle identity for the empirical scalar measurements,
up to pairing the probe with a single uniformly Lipschitz error. -/
noncomputable section
namespace HTOrbit.R
open Filter MeasureTheory Metric

variable {d : Shape} {G Y : Type} [Group G] [TopologicalSpace Y] [MeasurableSpace Y]
  {μ : Measure Y} {w : World d G Y μ} {a : G →* Maps d}
  {U : Fin d.p → G → C(Y,ℝ) → Weight d}

private theorem mul_integrable {u v : Weight d} (hu : lip u) (hv : signal v) (m : ℕ) :
    Integrable (fun x => u m x * v m x) := by
  obtain ⟨hc, C, _, _, ho⟩ := hv
  apply ((hu.continuous m).mul (hc m)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E d) C)
  intro x hx
  have h : C < ‖x‖ := by simpa [mem_closedBall] using hx
  simp [ho m x h]

private theorem leading (ha : ∀ g, uniformD (a g)) (hs : ∀ i b W, signal (U i b W))
    (hm : EmpLaw w a U) (g h : G) (i : Fin d.p) (b : G) (j : Ind d) (W : C(Y,ℝ))
    (m : ℕ) :
    (∫ x, pull (fderiv ℝ (a h m : E d → E d) x) (form (a g m) (a h m x)) j *
      U i b W m x) =
    ∑ k : Ind d, ∫ x, forms (a g) m x k * U i (b*h⁻¹) (shifted w h j k W) m x := by
  rw [← (ha h⁻¹).change m _, ← integral_finsetSum Finset.univ
    (f := fun k x => forms (a g) m x k * U i (b*h⁻¹) (shifted w h j k W) m x)
    (fun k _ => A.prod_integrable ((ha g).signal k) (hs i _ _) m)]
  apply integral_congr_ae
  filter_upwards with y
  have hcancel : a h m (a h⁻¹ m y) = y := by
    rw [map_inv, Pi.inv_apply]
    exact (a h m).apply_symm_apply y
  rw [hcancel, pull, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [hm i b h j k W m y]
  unfold forms
  ring

/-- Changing variables by the inverse actor turns each leading summand into
the corresponding shifted profile. The same error works for all sample indices. -/
theorem empirical (ha : ∀ g, uniformD (a g)) (hs : ∀ i b W, signal (U i b W))
    (hm : EmpLaw w a U) (g h : G) (i : Fin d.p) (b : G) (j : Ind d) (W : C(Y,ℝ)) :
    ∃ L : Weight d, lip L ∧ ∀ m,
      (∫ x, forms (a (g*h)) m x j * U i b W m x) -
        (∫ x, forms (a h) m x j * U i b W m x) =
        (∑ k : Ind d, ∫ x, forms (a g) m x k * U i (b*h⁻¹) (shifted w h j k W) m x) +
          (∫ x, L m x * U i b W m x) := by
  let L : Weight d := fun m x => forms (a (g*h)) m x j - forms (a h) m x j -
    pull (fderiv ℝ (a h m : E d → E d) x) (form (a g m) (a h m x)) j
  have hl : lip L := by
    unfold L forms
    rw [map_mul]
    exact (ha g).form_chain (ha h) j
  refine ⟨L, hl, ?_⟩
  intro m
  have h₁ := A.prod_integrable ((ha (g*h)).signal j) (hs i b W) m
  have h₂ := A.prod_integrable ((ha h).signal j) (hs i b W) m
  have h₃ := mul_integrable hl (hs i b W) m
  have hd : Integrable (fun x =>
      forms (a (g*h)) m x j * U i b W m x - forms (a h) m x j * U i b W m x) :=
    h₁.sub h₂
  rw [← sub_eq_iff_eq_add, ← integral_sub h₁ h₂, ← integral_sub hd h₃,
    ← leading ha hs hm g h i b j W m]
  apply integral_congr_ae
  filter_upwards with x
  unfold L
  ring

end HTOrbit.R
