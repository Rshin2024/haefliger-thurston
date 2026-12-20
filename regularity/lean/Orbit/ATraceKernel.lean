import Orbit.ATraceRow
import Orbit.ATraceSq
import Orbit.VMatrix
import Orbit.VMass

/-! The nonnegative kernel recording the mass removed during k iterations
of the residual of a rectangular contraction. -/
noncomputable section
namespace HTOrbit.V
open MeasureTheory ContinuousLinearMap
open scoped ENNReal

section Kernel

variable {I J : Type}

/-- Sum the squared entries over all row labels and all iterations first.
The two remaining indices are the endpoints of a transport. -/
def traceKernel (U : H I →L[ℝ] H (J × I)) (k : ℕ) (a b : I) : ℝ≥0∞ :=
  ∑' j : J, ∑ i ∈ Finset.range k,
    ENNReal.ofReal ((entry (U.comp (iterate U i)) (j,a) b)^2)

private lemma trace_row_sq (U : H I →L[ℝ] H (J × I)) (k : ℕ) (j : J) (o : I) :
    (∑' a : I, ∑ i ∈ Finset.range k,
      ENNReal.ofReal ((entry (U.comp (iterate U i)) (j,o) a)^2)) =
    ENNReal.ofReal (∑ i ∈ Finset.range k,
      ‖adjoint (U.comp (iterate U i)) (δ (j,o))‖^2) := by
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro i _
  refine Eq.trans ?_ (trace_sq _)
  apply tsum_congr
  intro a
  rw [← adj_entry]
  rfl

end Kernel

variable {G J : Type} [Group G] [Countable G] {s : Space G}
  {U : ∀ x : s.X, H (s.O x) →L[ℝ] H (J × s.O x)}

theorem trace_kernel_row (hnorm : ∀ x, ‖U x‖ ≤ 1) (E : J → Set s.X)
    (hoff : ∀ x w j (a : s.O x), s.T a.val x ∉ E j → U x w (j,a) = 0)
    (k : ℕ) (x : s.X) :
    (∑' a, traceKernel (U x) k (s.o x) a) ≤
      ∑' j, (E j).indicator (fun _ => (1:ℝ≥0∞)) x := by
  unfold traceKernel
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [trace_row_sq]
  by_cases hx : x ∈ E j
  · rw [Set.indicator_of_mem hx]
    exact (ENNReal.ofReal_le_ofReal (trace_row (hnorm x) k j (s.o x))).trans_eq
      ENNReal.ofReal_one
  · have hy : s.T (s.o x).val x ∉ E j := by rwa [s.o_val, s.T_one]
    have he := trace_off j (s.o x) (U := U x) (fun w => hoff x w j (s.o x) hy)
    simp only [he, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
      ENNReal.ofReal_zero, Set.indicator_of_notMem hx, le_refl]

theorem trace_kernel_mass [Countable J] (hU : Compatible s U) (k : ℕ) :
    (∫⁻ x, ∑' a, traceKernel (U x) k (s.o x) a ∂s.μ) =
      ∫⁻ x, ∑' a, traceKernel (U x) k a (s.o x) ∂s.μ := by
  refine s.mass (fun x => traceKernel (U x) k) ?_ ?_
  · intro a b
    exact Measurable.tsum fun j =>
      Finset.measurable_fun_sum _ fun i _ =>
        (((hU.comp (hU.iterate i)).meas j a b).pow_const (2:ℕ)).ennreal_ofReal
  · intro x h a b
    apply tsum_congr
    intro j
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun z : ℝ => ENNReal.ofReal (z^2))
      ((hU.comp (hU.iterate i)).equiv x h j a b)

end HTOrbit.V
