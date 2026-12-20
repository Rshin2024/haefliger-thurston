import Orbit.ATraceKernel
import Orbit.ATraceColumn

/-! A trace inequality via mass transport of squared entries, avoiding
any integrability assumptions on the diagonal of an identity operator. -/
noncomputable section
namespace HTOrbit.V
open MeasureTheory
open scoped ENNReal

variable {G J : Type} [Group G] [Countable G] [Countable J] {s : Space G}
  {U : ∀ x : s.X, H (s.O x) →L[ℝ] H (J × s.O x)}

/-- For a compatible contraction with rows supported on the exceptional sets,
the integrated diagonal loss is bounded uniformly in the number of powers. -/
theorem trace_bound (hU : Compatible s U) (hnorm : ∀ x, ‖U x‖ ≤ 1)
    (E : J → Set s.X) (hE : ∀ j, MeasurableSet (E j))
    (hoff : ∀ x w j (a : s.O x), s.T a.val x ∉ E j → U x w (j,a) = 0)
    (k : ℕ) :
    (∫⁻ x, ENNReal.ofReal (1 - entry (iterate (U x) k) (s.o x) (s.o x)) ∂s.μ) ≤
      2 * ∑' j, s.μ (E j) := by
  calc
    _ ≤ ∫⁻ x, 2 * ∑' a, traceKernel (U x) k a (s.o x) ∂s.μ :=
      lintegral_mono fun x => trace_column (hnorm x) k (s.o x)
    _ = 2 * ∫⁻ x, ∑' a, traceKernel (U x) k (s.o x) a ∂s.μ := by
      rw [lintegral_const_mul' _ _ (by norm_num), trace_kernel_mass hU]
    _ ≤ 2 * ∫⁻ x, ∑' j, (E j).indicator (fun _ => (1:ℝ≥0∞)) x ∂s.μ :=
      mul_le_mul_right (lintegral_mono (trace_kernel_row hnorm E hoff k)) _
    _ = _ := by
      rw [lintegral_tsum (f := fun j => (E j).indicator (fun _ => (1:ℝ≥0∞)))
        (fun j => (measurable_const.indicator (hE j)).aemeasurable)]
      exact congrArg (fun z : ℝ≥0∞ => 2*z)
        (tsum_congr fun j => lintegral_indicator_one (hE j))

#print axioms trace_bound

end HTOrbit.V
