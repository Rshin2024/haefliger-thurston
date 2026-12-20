import Family.JacMatrix

/-! # Uniform smallness of the derivative near a coincidence set

Clip a component at scale u² by u² arctan(f/u²). Integrating by parts
against its first derivative bounds the squared derivative near zero
by the volume of the fixed support times the second-derivative bound
and u². The L¹ estimate follows entry by entry.
-/
noncomputable section
namespace HTFamily
open MeasureTheory Filter Set Metric Critical
open scoped ContDiff Topology
variable {d : ℕ} [NeZero d]

theorem derivative_small (C ε : ℝ) (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ a b : D d, ctrl C a → ctrl C b →
      (∫ x in {x : E d | dist (a x) (b x) ≤ t},
        ‖fderiv ℝ (a : E d → E d) x - fderiv ℝ (b : E d → E d) x‖) ≤ ε := by
  let V := volume.real (closedBall (0 : E d) C)
  let M := C + C
  let K := (2*(d:ℝ)) * (2*d) * (1 + 4*M) * V
  have h0 : 0 < C := zero_lt_one.trans_le hc
  have hk : 0 ≤ K := by
    have hv : 0 ≤ V := measureReal_nonneg
    unfold K M
    positivity
  let u := ε / (1 + K)
  have hu : 0 < u := div_pos he (by linarith)
  refine ⟨u^2,by positivity,?_⟩
  intro a b ha hb
  let f := (a : E d → E d) - (b : E d → E d)
  have h2 : 2 ≤ d+1 := by have := NeZero.pos d; omega
  have hA : ContDiff ℝ 2 (a : E d → E d) := ha.1.regular.of_le (by exact_mod_cast h2)
  have hB : ContDiff ℝ 2 (b : E d → E d) := hb.1.regular.of_le (by exact_mod_cast h2)
  have hf : ContDiff ℝ 2 f := hA.sub hB
  have supp : tsupport f ⊆ closedBall 0 C := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    by_contra hn
    exact hx (by simp [f,ha.1.supp x hn,hb.1.supp x hn])
  have der (x : E d) : ‖iteratedFDeriv ℝ 2 f x‖ ≤ M := by
    have eq : f = ((a : E d → E d)-id) - ((b : E d → E d)-id) := by
      rw [sub_sub_sub_cancel_right]
    rw [eq,iteratedFDeriv_sub (f:=(a : E d → E d) - id) (g:=(b : E d → E d) - id) (hA.sub contDiff_id) (hB.sub contDiff_id),Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add (ha.1.size x 2 h2) (hb.1.size x 2 h2))
  have meas := measurableSet_le (hA.continuous.dist hB.continuous).measurable (measurable_const (a:=u^2))
  have hentry := Jac.integral_matrix hf supp der u hu _ meas (fun x h => by
    change ‖a x - b x‖ ≤ _
    rwa [← dist_eq_norm])
  have e (x : E d) : fderiv ℝ f x =
      fderiv ℝ (a : E d → E d) x - fderiv ℝ (b : E d → E d) x :=
    fderiv_sub (hA.differentiable (by norm_num) x) (hB.differentiable (by norm_num) x)
  simp_rw [e] at hentry
  apply hentry.trans
  calc
    _ = u*K := by unfold K V; ring
    _ ≤ u*(1+K) := mul_le_mul_of_nonneg_left (by linarith) hu.le
    _ = ε := div_mul_cancel₀ ε (by linarith)

#print axioms derivative_small
end HTFamily
