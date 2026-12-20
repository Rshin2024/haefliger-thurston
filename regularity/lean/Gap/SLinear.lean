import Gap.SHaarBase
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Ring

/-! # The affine comparison has bounded support and zero integral -/
noncomputable section
namespace Gap.S
open MeasureTheory Set
variable {N X R r : ℝ} {A : Mat ℝ}

private theorem lin_support (h : Params N X R) (hr : Root A N R r) {x u : ℝ}
    (hx : lin N A r x u ≠ 0) : |x-r| ≤ R := by
  have hn := zero_lt_one.trans_le h.n
  have ha : haar N u x ≠ 0 := fun e => hx (by simp [lin, e])
  have hb : haar N u (tangent A r x) ≠ 0 := fun e => hx (by simp [lin, e])
  obtain ⟨ha₁, ha₂⟩ := haar_interval hn ha
  obtain ⟨hb₁, hb₂⟩ := haar_interval hn hb
  have hs : 0 < |slope A r| :=
    pos_of_mul_pos_left (zero_lt_one.trans_le hr.slope_large) (zero_le_one.trans h.width)
  apply le_of_mul_le_mul_left _ hs
  calc
    _ = |tangent A r x - x| := by rw [tangent, add_sub_cancel_left, abs_mul]
    _ ≤ 1/N := abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ _ := (div_le_iff₀ hn).mpr (by nlinarith only [hr.slope_large])

theorem linAt_support (h : Params N X R) (hr : Root A N R r) {x : ℝ}
    (hx : linAt N A r x ≠ 0) : |x-r| ≤ R := by
  by_contra hbad
  have e : lin N A r x = 0 := by
    funext u
    exact Classical.byContradiction fun hu => hbad (lin_support h hr (u := u) hu)
  exact hx (by simp [linAt, e])

private def linFactor (N : ℝ) (A : Mat ℝ) (r : ℝ) :=
  |cut r| * (|A.den r|⁻¹ * Real.sqrt N)

private theorem lin_dom (N : ℝ) (A : Mat ℝ) (r x u : ℝ) :
    |lin N A r x u| ≤ linFactor N A r * |haar N u x| := by
  unfold lin linFactor
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ |A.den r|⁻¹ by positivity),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (haar_bound N u (tangent A r x)) (by positivity))
    (abs_nonneg _)) (abs_nonneg _)

private theorem lin_meas (N : ℝ) (A : Mat ℝ) (r : ℝ) :
    Measurable (fun z : ℝ × ℝ => lin N A r z.1 z.2) := by
  have ht : Measurable (fun z : ℝ × ℝ => tangent A r z.1) := by unfold tangent; fun_prop
  exact measurable_const.mul ((measurable_const.mul
    ((haar_meas N).comp (measurable_snd.prodMk ht))).mul
    ((haar_meas N).comp (measurable_snd.prodMk measurable_fst)))

theorem lin_int (h : Params N X R) (hr : Root A N R r) (x : ℝ) :
    Integrable (lin N A r x) := by
  by_cases hx : |x-r| ≤ R
  · have hn := zero_lt_one.trans_le h.n
    have hm : Measurable (lin N A r x) :=
      (lin_meas N A r).comp (measurable_const.prodMk measurable_id)
    refine ((haar_int hn x).abs.const_mul (linFactor N A r)).mono' hm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]
      exact lin_dom N A r x u
  · have e : lin N A r x = 0 := by
      funext u
      exact Classical.byContradiction fun hu => hx (lin_support h hr (u := u) hu)
    rw [e]
    exact integrable_zero _ _ _

private theorem haar_move (N x y z : ℝ) :
    haar N (y+x) (x+z) = haar N y z := by
  simp only [haar, add_comm y x, add_assoc x y, add_le_add_iff_left, add_lt_add_iff_left]

private theorem lin_move (N : ℝ) (A : Mat ℝ) (r x y : ℝ) :
    lin N A r x (y+x) =
      cut r * (|A.den r|⁻¹ * haar N y (slope A r * (x-r)) * haar N y 0) := by
  have he := haar_move N x y 0
  rw [add_zero] at he
  rw [lin, tangent, haar_move, he]

private theorem lin_move_int (h : Params N X R) (hr : Root A N R r) :
    Integrable (Function.uncurry fun x y => lin N A r x (y+x)) (volume.prod volume) := by
  let w := (Icc (r-R) (r+R)).indicator (fun _ => linFactor N A r)
  have hi : Integrable w :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hh := (haar_int (zero_lt_one.trans_le h.n) 0).abs
  have hm : Measurable (Function.uncurry fun x y => lin N A r x (y+x)) :=
    (lin_meas N A r).comp (measurable_fst.prodMk (measurable_snd.add measurable_fst))
  refine (hi.mul_prod hh).mono' hm.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall ?_
  rintro ⟨x,y⟩
  change ‖lin N A r x (y+x)‖ ≤ w x * |haar N y 0|
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ Icc (r-R) (r+R)
  · have he := haar_move N x y 0
    rw [add_zero] at he
    rw [show w x = linFactor N A r from indicator_of_mem hx _, ← he]
    exact lin_dom N A r x (y+x)
  · have he : lin N A r x (y+x) = 0 := by
      by_contra hu
      obtain ⟨h₁,h₂⟩ := abs_le.mp (lin_support h hr hu)
      exact hx ⟨by linarith, by linarith⟩
    rw [he, abs_zero, show w x = 0 from indicator_of_notMem hx _, zero_mul]

private theorem linAt_move (N : ℝ) (A : Mat ℝ) (r : ℝ) :
    linAt N A r = fun x => ∫ y, lin N A r x (y+x) := by
  funext x
  exact (integral_add_right_eq_self (μ := volume) (lin N A r x) x).symm

theorem linAt_int (h : Params N X R) (hr : Root A N R r) :
    Integrable (linAt N A r) := by
  rw [linAt_move]
  exact (lin_move_int h hr).integral_prod_left

theorem linAt_zero (h : Params N X R) (hr : Root A N R r) :
    (∫ x, linAt N A r x) = 0 := by
  have he (y : ℝ) : (∫ x, lin N A r x (y+x)) = 0 := by
    simp_rw [lin_move]
    rw [integral_const_mul, integral_mul_const, integral_const_mul,
      integral_sub_right_eq_self (fun z => haar N y (slope A r * z)) r,
      Measure.integral_comp_mul_left, haar_zero (zero_lt_one.trans_le h.n),
      smul_zero, mul_zero, zero_mul, mul_zero]
  rw [linAt_move, integral_integral_swap (lin_move_int h hr)]
  simp only [he, integral_zero]

end Gap.S
