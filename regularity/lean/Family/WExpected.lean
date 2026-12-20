import Family.WBounds
import Family.JacSmall
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Pass pointwise expectation estimates to the integral observations.
The derivative discrepancy is charged only on a coincidence neighborhood. -/

noncomputable section
namespace HTFamily
open Metric MeasureTheory Filter
open scoped Topology ContDiff

variable {d : ℕ} {C : ℝ}

private lemma expected_pay (p : ProbeCfg d C) (t : ℝ) :
    Integrable (pay p t) volume ∧
    (∫ y, pay p t y) = ∫ y in {y : E d | dist (p.g y) (p.h y) ≤ t},
      ‖fderiv ℝ (p.g : E d → E d) y - fderiv ℝ (p.h : E d → E d) y‖ := by
  let F := fun y => ‖fderiv ℝ (p.g : E d → E d) y - fderiv ℝ (p.h : E d → E d) y‖
  have h1 : 1 ≤ d + 1 := by omega
  have hg : ContDiff ℝ 1 (p.g : E d → E d) := p.cg.1.regular.of_le (by exact_mod_cast h1)
  have hh : ContDiff ℝ 1 (p.h : E d → E d) := p.ch.1.regular.of_le (by exact_mod_cast h1)
  have hF : Integrable F volume := by
    have hcont : Continuous F :=
      ((hg.continuous_fderiv (by norm_num)).sub (hh.continuous_fderiv (by norm_num))).norm
    apply hcont.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall (0 : E d) C)
    intro y hy
    have he : (p.g : E d → E d) =ᶠ[𝓝 y] (p.h : E d → E d) :=
      (isClosed_closedBall.isOpen_compl.eventually_mem hy).mono
        (fun w hw => (p.cg.1.supp w hw).trans (p.ch.1.supp w hw).symm)
    simp only [F, he.fderiv_eq, sub_self, norm_zero]
  let S := {y : E d | dist (p.g y) (p.h y) ≤ t}
  have hS : MeasurableSet S :=
    measurableSet_le (hg.continuous.dist hh.continuous).measurable measurable_const
  have he : pay p t = S.indicator F := by
    funext y
    simp [pay, S, Set.indicator, F]
  rw [he]
  exact ⟨hF.indicator hS, integral_indicator hS⟩

private lemma expected_pay_mono (p : ProbeCfg d C) {s t : ℝ} (hst : s ≤ t) (y : E d) :
    pay p s y ≤ pay p t y := by
  by_cases h : dist (p.g y) (p.h y) ≤ s
  · simp [pay, h, h.trans hst]
  · rw [pay, ite_eq_right h, pay]
    split <;> simp

private lemma expected_integral_bound {ι : Type} [Fintype ι]
    (f : ι → Scalar d) (m v : Scalar d) (R b η : ℝ)
    (hb : 0 ≤ b) (hf : ∀ i, Integrable (f i) volume) (hm : Integrable m volume)
    (hf0 : ∀ i y, R < ‖y‖ → f i y = 0) (hm0 : ∀ y, R < ‖y‖ → m y = 0)
    (hv : Integrable v volume) (hv0 : ∀ y, 0 ≤ v y) (hvi : (∫ y, v y) ≤ η)
    (h : ∀ y, |avg (fun i => f i y) - m y| ≤ b * (η + v y)) :
    |avg (fun i => ∫ y, f i y) - ∫ y, m y| ≤ b * (capVol d R * η + η) := by
  have ha : Integrable (fun y => avg (fun i => f i y)) volume :=
    (integrable_finsetSum Finset.univ (f := f) (fun i _ => hf i)).div_const _
  have hmean : (∫ y, avg (fun i => f i y)) = avg (fun i => ∫ y, f i y) := by
    unfold avg
    rw [integral_div, integral_finsetSum Finset.univ (f := f) (fun i _ => hf i)]
  let B := closedBall (0 : E d) R
  have hz : ∀ y ∉ B, avg (fun i => f i y) - m y = 0 := by
    intro y hy
    have hout : R < ‖y‖ := by simpa [B, Metric.mem_closedBall] using hy
    simp [avg, fun i => hf0 i y hout, hm0 y hout]
  have he : Integrable (fun _ : E d => η) (volume.restrict B) :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  have hw : Integrable v (volume.restrict B) := hv.integrableOn
  have hg : Integrable (fun y => b * (η + v y)) (volume.restrict B) :=
    (he.add hw).const_mul b
  rw [← hmean, ← integral_sub ha hm, ← Real.norm_eq_abs,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine le_trans (norm_integral_le_of_norm_le hg (Eventually.of_forall fun y => ?_)) ?_
  · rw [Real.norm_eq_abs]
    exact h y
  · rw [integral_const_mul, integral_add he hw, setIntegral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      ((setIntegral_le_integral hv (Eventually.of_forall hv0)).trans hvi) _) hb

private lemma expected_scale (L t : ℝ) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, 2 * (L * (wh n ^ 8)⁻¹) ≤ t := by
  have hw : Tendsto wh atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hw.eventually (eventually_ge_atTop (2*L/t))] with n hn
  have h1 : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hp := zero_lt_one.trans_le h1
  rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hp _), mul_comm t]
  exact (div_le_iff₀ ht).mp (hn.trans (le_self_pow₀ h1 (by decide)))

theorem expected [NeZero d] (env : Envelope d) (hp : WavePoint d) : Expected d := by
  intro x r β a L C ε hr _ ha _ hc hε
  obtain ⟨b,hb,hpoint⟩ := hp C a hc ha
  obtain ⟨B,_,henv⟩ := env C a hc ha
  let R := waveRadius x r C
  let V := capVol d R
  have hv : 0 ≤ V := measureReal_nonneg
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hd : 0 < b * (V+1) := by positivity
  let η := ε / (b * (V+1))
  have hη : 0 < η := div_pos hε hd
  obtain ⟨t,ht,hder⟩ := derivative_small (d := d) C η hc hη
  refine ⟨η,hη,?_⟩
  filter_upwards [expected_scale L (min t 1) (lt_min ht zero_lt_one)] with n hn
  intro G Ω _ hΩ u hG hu p k
  have unit (z : Cell d n → Ω) : UnitData p (sample u z) hG B :=
    henv hr hG p _ fun i => hu.valid (z i)
  let z₀ : Cell d n → Ω := fun _ => Classical.choice hΩ
  obtain ⟨hint,heq⟩ := expected_pay p t
  have hcost : (∫ y, pay p t y) ≤ η := heq.trans_le (hder p.g p.h p.cg p.ch)
  have hpos (y : E d) : 0 ≤ pay p t y := by
    unfold pay
    split <;> simp
  refine le_trans (expected_integral_bound
    (fun z : Cell d n → Ω => pt p k G (sample u z)) (centerPt G k) (pay p t)
    R b η hb0.le (fun z => (unit z).int k) ((unit z₀).cint k)
    (fun z => (unit z).po k) ((unit z₀).coff k)
    hint hpos hcost ?_) ?_
  · intro y
    exact (hpoint hG hu hη hn (min_le_right t 1) p k y).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (expected_pay_mono p (min_le_left t 1) y) _) hb0.le)
  · change b * (V * η + η) ≤ ε
    calc
      _ = η * (b * (V+1)) := by ring
      _ ≤ ε := (div_mul_cancel₀ ε hd.ne').le

end HTFamily
