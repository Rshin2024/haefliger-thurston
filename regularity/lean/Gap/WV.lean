import Gap.WVSplit
import Gap.WActCons
import Gap.WScalar
import Mathlib.MeasureTheory.Integral.Pi

/-! Product tests are in L², and the first-coordinate partial pairing
produces exactly the product pairing after integration in the other coordinates. -/

noncomputable section
namespace Gap.W
open MeasureTheory

variable {δ e : ℝ} (S : ScalarData δ e) {n : ℕ}

lemma vv_meas (l : Fin n → S.J) : Measurable (vv S l) :=
  Finset.measurable_prod (f := fun i (x : X n) => v S (l i) (x i)) Finset.univ
    (fun i _ => (v_meas S (l i)).comp (measurable_pi_apply i))

private lemma v_sq_int (j : S.J) : Integrable (fun x => v S j x ^ 2) volume := by
  obtain ⟨C,hC⟩ := v_bound S j
  simp only [sq]
  apply (v_int S j).bdd_mul (c := C) (v_meas S j).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x

theorem vv_mem (l : Fin n → S.J) : MemLp (vv S l) 2 volume := by
  refine (memLp_two_iff_integrable_sq (vv_meas S l).aestronglyMeasurable).mpr ?_
  simp only [vv, ← Finset.prod_pow]
  exact Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
    (f := fun i x => v S (l i) x ^ 2) (fun i => v_sq_int S (l i))

lemma vv_pair {f : X n → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (l : Fin n → S.J) : Integrable (fun x => vv S l x * f x) volume :=
  (vv_mem S l).integrable_mul (hf.memLp_of_hasCompactSupport (μ := volume) (p := 2) hfc)

lemma vv_part {f : X (n+1) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (j : S.J) (l : Fin n → S.J) :
    (∫ y, vv S l y * part S j f y) = ∫ x, vv S (Fin.cons j l) x * f x := by
  rw [integral_cons _ (vv_pair S hf hfc (Fin.cons j l))]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  change vv S l y * part S j f y = ∫ t : ℝ, vv S (Fin.cons j l) (Fin.cons t y) * f (Fin.cons t y)
  rw [part, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  change vv S l y * (v S j t * f (Fin.cons t y)) =
    vv S (Fin.cons j l) (Fin.cons t y) * f (Fin.cons t y)
  rw [vv_cons]
  ring

theorem vv_part_sum {f : X (n+1) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    (∑ j : S.J, ∑ l : Fin n → S.J, (∫ y, vv S l y * part S j f y)^2) =
      ∑ l : Fin (n+1) → S.J, (∫ x, vv S l x * f x)^2 := by
  rw [sum_cons (fun l => (∫ x, vv S l x * f x)^2)]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    congrArg (fun a : ℝ => a^2) (vv_part S hf hfc j l)

end Gap.W
