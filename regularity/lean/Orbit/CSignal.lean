import Orbit.AFlatDefs
import Orbit.CLogJet

/-! Compact support and a uniform bound for the logarithmic Jacobian tensors. -/

noncomputable section
namespace HTOrbit

open Filter Metric
open scoped Topology

variable {d : Shape}

theorem norm_form_le (f : D d) (x : E d) :
    ‖form f x‖ ≤ ‖iteratedFDeriv ℝ d.d (fun y => Real.log |jac f y|) x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_
  simpa [form, basis] using
    (iteratedFDeriv ℝ d.d (fun y => Real.log |jac f y|) x).le_opNorm
      (fun j => basis (a j))

theorem ctrl.continuous_form {C : ℝ} {f : D d} (hf : ctrl C f) :
    Continuous (form f) :=
  continuous_pi fun a => (continuous_eval_const (fun j => basis (a j))).comp
    hf.log_regular.continuous_iteratedFDeriv'

theorem ctrl.form_zero_of_lt_norm {C : ℝ} {f : D d} (hf : ctrl C f)
    {x : E d} (hx : C < ‖x‖) : form f x = 0 := by
  have hout : x ∈ (closedBall (0 : E d) C)ᶜ := by
    simpa [Metric.mem_closedBall] using hx
  have hloc : (f : E d → E d) =ᶠ[𝓝 x] id :=
    (isClosed_closedBall.isOpen_compl.eventually_mem hout).mono
      (fun y hy => hf.1.supp y hy)
  have hlog : (fun y => Real.log |jac f y|) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hloc.eventuallyEq_nhds] with y hy
    rw [jac, hy.fderiv_eq, fderiv_id,
      show (ContinuousLinearMap.id ℝ (E d)).det = 1 from LinearMap.det_id,
      abs_one, Real.log_one]
  funext a
  rw [form, (hlog.iteratedFDeriv ℝ d.d).eq_of_nhds, iteratedFDeriv_const_of_ne (d.hd.ne')]
  rfl

theorem uniformD.good {g : Maps d} (hg : uniformD g) : good (forms g) := by
  obtain ⟨M, hM, hb⟩ := hg.log_bound
  obtain ⟨C, _, hc⟩ := hg
  refine ⟨fun n => (hc n).continuous_form, max M C, hM.trans (le_max_left _ _), ?_, ?_⟩
  · intro n x
    exact (norm_form_le (g n) x).trans ((hb n x d.d le_rfl).trans (le_max_left _ _))
  · intro n x hx
    exact (hc n).form_zero_of_lt_norm ((le_max_right M C).trans_lt hx)

/-- Each logarithmic jet coordinate is a bounded signal on one compact ball. -/
theorem uniformD.signal {g : Maps d} (hg : uniformD g) (j : Ind d) :
    signal (fun m x => forms g m x j) := by
  obtain ⟨hc,C,hC,hb,hs⟩ := hg.good
  refine ⟨fun m => (continuous_apply j).comp (hc m),C,hC,?_,?_⟩
  · intro m x
    exact (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm (forms g m x) j).trans (hb m x))
  · intro m x hx
    exact congrFun (hs m x hx) j

end HTOrbit
