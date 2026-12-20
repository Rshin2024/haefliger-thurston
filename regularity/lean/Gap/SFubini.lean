import Gap.SSupport
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrability and Fubini's identity for the compact Haar trace. -/
noncomputable section
namespace Gap.S
open MeasureTheory Set
variable {N X : ℝ} {A : Mat ℝ}

/-- Joint measurability includes the value assigned at a pole. -/
theorem ker_meas (N : ℝ) (A : Mat ℝ) :
    Measurable (Function.uncurry (ker N A)) := by
  have hm : Measurable (fun z : ℝ × ℝ => A.mob z.1) := by
    unfold Mat.mob Mat.den
    fun_prop
  have hu : Measurable (fun z : ℝ × ℝ => haar N z.2 (A.mob z.1)) :=
    (haar_meas N).comp (measurable_snd.prodMk hm)
  have hv : Measurable (fun z : ℝ × ℝ => haar N z.2 z.1) :=
    (haar_meas N).comp (measurable_snd.prodMk measurable_fst)
  have hc : Measurable (fun z : ℝ × ℝ => cut z.2) := by
    unfold cut
    fun_prop
  have hd : Measurable (fun z : ℝ × ℝ => |A.den z.1|⁻¹) := by
    unfold Mat.den
    fun_prop
  exact hc.mul ((hd.mul hu).mul hv)

/-- The Haar factor at the fixed spatial point gives an integrable majorant. -/
theorem ker_int (hn : 1 ≤ N) (hX : 1 ≤ X) (hd : A.det = 1) (hb : A.Bound X)
    (x : ℝ) : Integrable (ker N A x) := by
  have hN : 0 < N := zero_lt_one.trans_le hn
  have hm : Measurable (ker N A x) :=
    (ker_meas N A).comp (measurable_const.prodMk measurable_id)
  refine ((haar_int hN x).abs.const_mul (7*X*Real.sqrt N)).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs]
  exact ker_dom hn hX hd hb x u

theorem traceAt_bound (hn : 1 ≤ N) (hX : 1 ≤ X) (hd : A.det = 1) (hb : A.Bound X)
    (x : ℝ) : |traceAt N A x| ≤ 7*X := by
  have hN : 0 < N := zero_lt_one.trans_le hn
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  unfold traceAt
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (ker_int hn hX hd hb x).abs
    ((haar_int hN x).abs.const_mul (7*X*Real.sqrt N)) (ker_dom hn hX hd hb x)).trans ?_
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (haar_abs_int hN x) (by positivity)).trans_eq
  rw [← mul_div_assoc, mul_assoc, Real.mul_self_sqrt hN.le, mul_div_cancel_right₀ _ hN.ne']

theorem traceAt_support (hn : 1 ≤ N) (hX : 1 ≤ X) (hd : A.det = 1) (hb : A.Bound X)
    {x : ℝ} (hx : traceAt N A x ≠ 0) : x ∈ region A N X := by
  by_contra h
  have hz (u : ℝ) : ker N A x u = 0 :=
    of_not_not fun hu => h (ker_support hn hX hd hb hu).1
  exact hx (by simp [traceAt, hz])

/-- The joint kernel is supported on the fixed compact rectangle. -/
theorem ker_prod_int (hn : 1 ≤ N) (hX : 1 ≤ X) (hd : A.det = 1) (hb : A.Bound X) :
    Integrable (Function.uncurry (ker N A)) (volume.prod volume) := by
  let S := Icc (-6 : ℝ) 6 ×ˢ Icc (-5 : ℝ) 5
  have hk : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hi : Integrable (S.indicator fun _ => 7*X*N) (volume.prod volume) :=
    (integrableOn_const hk.measure_lt_top.ne).integrable_indicator hk.measurableSet
  refine hi.mono' (ker_meas N A).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz]
    exact ker_bound hn hX hd hb z.1 z.2
  · rw [indicator_of_notMem hz]
    have hzero : ker N A z.1 z.2 = 0 := by
      by_contra hne
      obtain ⟨ha,hu,_⟩ := ker_support hn hX hd hb hne
      exact hz ⟨abs_le.mp ha.1, abs_le.mp hu⟩
    exact (abs_eq_zero.mpr hzero).le

theorem traceAt_int (hn : 1 ≤ N) (hX : 1 ≤ X) (hd : A.det = 1) (hb : A.Bound X) :
    Integrable (traceAt N A) :=
  (ker_prod_int hn hX hd hb).integral_prod_left

theorem trc_eq (hn : 1 ≤ N) (hX : 1 ≤ X) (hd : A.det = 1) (hb : A.Bound X) :
    trc N A = N * ∫ x, traceAt N A x := by
  unfold trc traceAt
  rw [integral_integral_swap (ker_prod_int hn hX hd hb)]
  simp only [ker, integral_const_mul]

end Gap.S
