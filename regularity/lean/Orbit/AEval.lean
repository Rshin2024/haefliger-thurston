import Orbit.ARieszDefs
import Orbit.ASignal
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Scalar integral pairings of signals along an arbitrary ultrafilter. -/
noncomputable section
namespace HTOrbit
open Filter MeasureTheory Metric
open scoped Topology

variable {d : Shape}

/-- The empirical scalar pairing at the chosen ultrafilter. -/
def AEval (u : Ultrafilter ℕ) (x y : Weight d) : ℝ :=
  Filter.limUnder u.toFilter (fun n => ∫ z, x n z * y n z)

variable {x y z : Weight d}

private lemma AE_majorant (hx : signal x) (hy : signal y) :
    ∃ F : Scalar d, Integrable F ∧ ∀ n a, ‖x n a * y n a‖ ≤ F a := by
  obtain ⟨_, C, hC, bx, sx⟩ := hx
  obtain ⟨_, D, _, by', _⟩ := hy
  refine ⟨(closedBall (0 : E d) C).indicator (fun _ => C * D), ?_, ?_⟩
  · rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (isCompact_closedBall (0 : E d) C).measure_lt_top.ne
  intro n a
  by_cases ha : a ∈ closedBall (0 : E d) C
  · rw [Set.indicator_of_mem ha, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bx n a) (by' n a) (abs_nonneg _) (zero_le_one.trans hC)
  · rw [Set.indicator_of_notMem ha]
    rw [mem_closedBall_zero_iff] at ha
    rw [sx n a (lt_of_not_ge ha), zero_mul, norm_zero]

theorem AE_prod_integrable (hx : signal x) (hy : signal y) (n : ℕ) :
    Integrable (fun a => x n a * y n a) := by
  obtain ⟨_, hF, bound⟩ := AE_majorant hx hy
  exact hF.mono' ((hx.1 n).mul (hy.1 n)).aestronglyMeasurable
    (Eventually.of_forall (bound n))

variable (u : Ultrafilter ℕ)

theorem AE_lim (hx : signal x) (hy : signal y) :
    Tendsto (fun n => ∫ a, x n a * y n a) u.toFilter (𝓝 (AEval u x y)) := by
  obtain ⟨F, hF, bound⟩ := AE_majorant hx hy
  let s : ℕ → ℝ := fun n => ∫ a, x n a * y n a
  have ball : closedBall (0 : ℝ) (∫ a, F a) ∈ u.map s := by
    rw [Ultrafilter.mem_map]
    change ∀ᶠ n in u.toFilter, s n ∈ closedBall (0 : ℝ) (∫ a, F a)
    refine Eventually.of_forall fun n => mem_closedBall_zero_iff.mpr ?_
    exact norm_integral_le_of_norm_le hF (Eventually.of_forall (bound n))
  obtain ⟨a, _, ha⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ ball
  exact tendsto_nhds_limUnder ⟨a, ha⟩

theorem AE_add (hx : signal x) (hy : signal y) (hz : signal z) :
    AEval u (x + y) z = AEval u x z + AEval u y z := by
  unfold AEval
  apply Tendsto.limUnder_eq
  refine ((AE_lim u hx hz).add (AE_lim u hy hz)).congr (fun n => ?_)
  change (∫ a, x n a * z n a) + (∫ a, y n a * z n a) =
    ∫ a, (x n a + y n a) * z n a
  rw [← integral_add (AE_prod_integrable hx hz n) (AE_prod_integrable hy hz n)]
  simp only [add_mul]

theorem AE_smul (hx : signal x) (hy : signal y) (a : ℝ) :
    AEval u (a • x) y = a * AEval u x y := by
  unfold AEval
  apply Tendsto.limUnder_eq
  refine ((AE_lim u hx hy).const_mul a).congr (fun n => ?_)
  change a * (∫ b, x n b * y n b) = ∫ b, a * x n b * y n b
  simp only [mul_assoc, integral_const_mul]

theorem AE_symm (x y : Weight d) : AEval u x y = AEval u y x := by
  unfold AEval
  simp only [mul_comm (x _ _) (y _ _)]

theorem AE_nonneg (hx : signal x) : 0 ≤ AEval u x x := by
  exact ge_of_tendsto' (AE_lim u hx hx) fun n =>
    integral_nonneg fun a => mul_self_nonneg (x n a)

theorem AE_sub (hx : signal x) (hy : signal y) (hz : signal z) :
    AEval u (x - y) z = AEval u x z - AEval u y z := by
  apply eq_sub_iff_add_eq.mpr
  rw [← AE_add u (hx.sub hy) hy hz, sub_add_cancel]

/-- The discriminant proof also applies when one signal has zero seminorm. -/
theorem AE_cauchy (hx : signal x) (hy : signal y) :
    AEval u x y ^ 2 ≤ AEval u x x * AEval u y y := by
  have h (t : ℝ) : 0 ≤ AEval u x x * (t * t) + (2 * AEval u x y) * t + AEval u y y := by
    have ht := AE_nonneg u ((hx.smul t).add hy)
    rw [AE_add u (hx.smul t) hy ((hx.smul t).add hy),
      AE_smul u hx ((hx.smul t).add hy), AE_symm u x (t • x + y),
      AE_symm u y (t • x + y), AE_add u (hx.smul t) hy hx,
      AE_add u (hx.smul t) hy hy, AE_smul u hx hx, AE_smul u hx hy, AE_symm u y x] at ht
    exact ht.trans_eq (by ring)
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

theorem AE_signal_sum {ι : Type} {X : ι → Weight d} (h : ∀ i, signal (X i))
    (s : Finset ι) : signal (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact signal.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem AE_sum {ι : Type} {X : ι → Weight d} (h : ∀ i, signal (X i))
    (s : Finset ι) (hy : signal y) :
    AEval u (∑ i ∈ s, X i) y = ∑ i ∈ s, AEval u (X i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using AE_smul u (signal.zero (d := d)) hy 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, AE_add u (h i) (AE_signal_sum h s) hy, ih]

end HTOrbit
