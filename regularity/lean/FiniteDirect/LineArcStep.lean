import FiniteDirect.Order
import FiniteDirect.FrameInverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interpolate an increasing Cʳ scalar local diffeomorphism to the
identity beside a point it moves. Only the cutoff needs auxiliary smoothness. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.LineArc
open scoped ContDiff Topology
open Set Filter

structure Regular (f : ℝ → ℝ) (x : ℝ) : Prop where
  smooth : ∀ᶠ u in 𝓝 x, ContDiffAt ℝ FiniteDirect.order f u
  nz : deriv f x ≠ 0

variable {f : ℝ → ℝ} {x y : ℝ}

lemma derivative_continuous (h : ContDiffAt ℝ FiniteDirect.order f x) : ContinuousAt (deriv f) x :=
  (h.continuousAt_fderiv (by simp)).clm_apply continuousAt_const

private def step (y k t : ℝ) := Real.smoothTransition (k*(t-y)-1)

omit [FiniteDirect.Regularity] in
private lemma step_smooth (y k : ℝ) : ContDiff ℝ ∞ (step y k) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const)

omit [FiniteDirect.Regularity] in
private lemma step_sign (y k t a : ℝ) (h : 0 < k*a) : 0 ≤ deriv (step y k) t * a := by
  let j (r : ℝ) := k*(r-y)-1
  have hj : HasDerivAt j k t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).sub_const y).const_mul k).sub_const 1
  have hg : DifferentiableAt ℝ Real.smoothTransition (j t) :=
    (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _
  have he : deriv (step y k) t = deriv Real.smoothTransition (j t) * k :=
    (hg.hasDerivAt.comp t hj).deriv
  rw [he,mul_assoc]
  exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg h.le

private def interpolate (f : ℝ → ℝ) (y k t : ℝ) := f t + step y k t * (t - f t)

private lemma interp_regular {t k : ℝ} (hf : ∀ᶠ z in 𝓝 t, ContDiffAt ℝ FiniteDirect.order f z)
    (hp : 0 < deriv f t) (hs : 0 < k*(t - f t)) : Regular (interpolate f y k) t := by
  constructor
  · filter_upwards [hf] with z hz
    exact hz.add (((step_smooth y k).of_le (by simp)).contDiffAt.mul (contDiffAt_id.sub hz))
  have hg := (hf.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have ht := ((step_smooth y k).differentiable (by simp) t).hasDerivAt
  have hd : deriv (interpolate f y k) t =
      deriv f t + (deriv (step y k) t * (t - f t) + step y k t * (1 - deriv f t)) :=
    (hg.add (ht.mul ((hasDerivAt_id t).sub hg))).deriv
  have hnn : 0 ≤ step y k t := Real.smoothTransition.nonneg _
  have hle : step y k t ≤ 1 := Real.smoothTransition.le_one _
  have he := step_sign y k t _ hs
  rw [hd]
  apply ne_of_gt
  rcases hnn.eq_or_lt with hz|hz
  · rw [← hz]; linarith
  linarith [mul_nonneg (sub_nonneg.mpr hle) hp.le]

omit [FiniteDirect.Regularity] in
private lemma endpoints (f : ℝ → ℝ) (y k z : ℝ) (hz : 2 < k*(z-y)) :
    f =ᶠ[𝓝 y] interpolate f y k ∧ interpolate f y k =ᶠ[𝓝 z] id := by
  have hc : Continuous (fun t => k*(t-y)-1) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const
  constructor
  · filter_upwards [hc.continuousAt.eventually
      (gt_mem_nhds (show k*(y-y)-1 < 0 by linarith))] with t h
    rw [interpolate, step,Real.smoothTransition.zero_of_nonpos (le_of_lt h),zero_mul,add_zero]
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show 1 < k*(z-y)-1 by linarith))]
    with t h
  rw [interpolate,step,Real.smoothTransition.one_of_one_le (le_of_lt h),one_mul,add_sub_cancel]
  rfl

private lemma toward {s : ℝ} (hs : |s| = 1) (hy : 0 < s*(y - f y))
    (hf : ∀ᶠ u in 𝓝 y, ContDiffAt ℝ FiniteDirect.order f u) (hp : 0 < deriv f y) :
    ∃ z g, f =ᶠ[𝓝 y] g ∧ (∀ t ∈ uIcc y z, Regular g t) ∧ g =ᶠ[𝓝 z] id := by
  have hd : ContinuousAt (fun u => s*(u-f u)) y :=
    continuousAt_const.mul (continuousAt_id.sub hf.self_of_nhds.continuousAt)
  have hu := (hd.eventually (lt_mem_nhds hy)).and
    (((derivative_continuous hf.self_of_nhds).eventually (lt_mem_nhds hp)).and
      hf.eventually_nhds)
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp hu
  let z := y+s*(r/2)
  let k := (6/r)*s
  have hz : 2 < k*(z-y) := by
    have hss : s*s = 1 := by rw [← sq,← sq_abs,hs,one_pow]
    calc
      (2:ℝ) < 3 := by norm_num
      _ = (6/r*r)*(s*s)/2 := by rw [div_mul_cancel₀ _ hr.ne',hss]; norm_num
      _ = _ := by unfold k z; ring
  obtain ⟨h₁,h₂⟩ := endpoints f y k z hz
  refine ⟨z,interpolate f y k,h₁,fun t ht => ?_,h₂⟩
  have hd : dist z y < r := by
    rw [Real.dist_eq,show z-y = s*(r/2) from add_sub_cancel_left _ _,abs_mul,hs,one_mul,
      abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hc : (Metric.ball y r).OrdConnected := by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
  have hy' := he (hc.uIcc_subset (Metric.mem_ball_self hr) (Metric.mem_ball.mpr hd) ht)
  apply interp_regular hy'.2.2 hy'.2.1
  rw [show k*(t-f t) = (6/r)*(s*(t-f t)) from mul_assoc ..]
  exact mul_pos (by positivity) hy'.1


private lemma splice_pos (h : Regular f x) (hp : 0 < deriv f x) :
    ∃ y z g, (∀ t ∈ uIcc x y, Regular f t) ∧ f =ᶠ[𝓝 y] g ∧
      (∀ t ∈ uIcc y z, Regular g t) ∧ g =ᶠ[𝓝 z] id := by
  by_cases h0 : f =ᶠ[𝓝 x] id
  · have ht : ∀ u ∈ uIcc x x, Regular f u := by
      intro u hu
      rw [uIcc_self,mem_singleton_iff] at hu
      exact hu.symm ▸ h
    exact ⟨x,x,f,ht,EventuallyEq.rfl,ht,h0⟩
  have hu := ((derivative_continuous h.smooth.self_of_nhds).eventually
    (lt_mem_nhds hp)).and h.smooth.eventually_nhds
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp hu
  have hv : ∃ y, y ∈ Metric.ball x r ∧ f y ≠ y := by
    by_contra! e
    exact h0 (Filter.mem_of_superset (Metric.ball_mem_nhds x hr) fun y hy => e y hy)
  obtain ⟨y,hy,hne⟩ := hv
  have hc : (Metric.ball x r).OrdConnected := by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
  have hx (t) (ht : t ∈ uIcc x y) : Regular f t :=
    let e := he (hc.uIcc_subset (Metric.mem_ball_self hr) hy ht)
    ⟨e.2,(show 0 < deriv f t from e.1).ne'⟩
  have es : ∃ s : ℝ, |s| = 1 ∧ 0 < s*(y - f y) := by
    rcases lt_or_gt_of_ne hne with h₁|h₁
    · exact ⟨1,abs_one,by linarith⟩
    exact ⟨-1,by simp,by linarith⟩
  obtain ⟨s,hs,hs'⟩ := es
  obtain ⟨z,g,h₁,h₂,h₃⟩ := toward hs hs' (he hy).2 (he hy).1
  exact ⟨y,z,g,hx,h₁,h₂,h₃⟩

lemma Regular.neg (h : Regular f x) : Regular (-f) x := by
  refine ⟨h.smooth.mono fun _ e => e.neg,?_⟩
  change fderiv ℝ (-f) x 1 ≠ 0
  rw [fderiv_neg]
  exact neg_ne_zero.mpr h.nz

/-- Slide along f to y, then along g to z. At each switch the germs agree. -/
theorem splice (h : Regular f x) :
    ∃ y z g, (∀ t ∈ uIcc x y, Regular f t) ∧ f =ᶠ[𝓝 y] g ∧
      (∀ t ∈ uIcc y z, Regular g t) ∧ (g =ᶠ[𝓝 z] id ∨ g =ᶠ[𝓝 z] (-id)) := by
  rcases lt_or_gt_of_ne h.nz with hn|hp
  · have he : 0 < deriv (-f) x := by
      change 0 < fderiv ℝ (-f) x 1
      rw [fderiv_neg]
      exact neg_pos.mpr hn
    obtain ⟨y,z,g,hg,ha,hb,hc⟩ := splice_pos h.neg he
    refine ⟨y,z,-g,fun t ht => ?_,?_,fun t ht => (hb t ht).neg,Or.inr ?_⟩
    · simpa only [neg_neg] using (hg t ht).neg
    · simpa only [neg_neg] using ha.neg
    exact hc.neg
  obtain ⟨y,z,g,hg,ha,hb,hc⟩ := splice_pos h hp
  exact ⟨y,z,g,hg,ha,hb,Or.inl hc⟩

end FiniteOrderTools.FiniteGerms.LineArc
