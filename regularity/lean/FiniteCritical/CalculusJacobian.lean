import FiniteCritical.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt

/-!
# Conjugation and the half-density action

The determinant estimate comes from the polynomial formula in a basis
and the mean value inequality on the unit ball about the identity.
The conjugation error involves no modulus of the top derivative.
-/

noncomputable section

namespace Critical.Calculus

open FiniteOrderTools.Rapid
open scoped ContDiff

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem det_smooth : ContDiff ℝ 1 (fun L : E →L[ℝ] E => L.det) := by
  classical
  let b := Module.finBasis ℝ E
  change ContDiff ℝ 1 (fun L : E →L[ℝ] E => LinearMap.det L.toLinearMap)
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  intro i _
  let a : (E →L[ℝ] E) →ₗ[ℝ] ℝ := {
    toFun := fun L => LinearMap.toMatrix b b L.toLinearMap (σ i) i
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  exact a.toContinuousLinearMap.contDiff

theorem det_cost_exists : ∃ c : ℝ, 1 ≤ c ∧ ∀ L : E →L[ℝ] E,
    ‖L - ContinuousLinearMap.id ℝ E‖ ≤ 1 →
    |L.det - 1| ≤ c * ‖L - ContinuousLinearMap.id ℝ E‖ := by
  let I := ContinuousLinearMap.id ℝ E
  let D := fun L : E →L[ℝ] E => L.det
  have hd : ContDiff ℝ 1 D := det_smooth E
  let := FiniteDimensional.proper ℝ (E →L[ℝ] E)
  obtain ⟨c,hc⟩ := (isCompact_closedBall I (1 : ℝ)).exists_bound_of_continuousOn
    (hd.continuous_fderiv (by simp)).continuousOn
  refine ⟨max 1 c, le_max_left _ _, ?_⟩
  intro L hL
  have he : D I = 1 := LinearMap.det_id
  have hz : L ∈ Metric.closedBall I 1 := by rwa [Metric.mem_closedBall, dist_eq_norm_sub]
  have hm := (convex_closedBall I (1 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd.differentiable (by simp) z) hc
    (Metric.mem_closedBall_self zero_le_one) hz
  rw [he, Real.norm_eq_abs] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

def detCost : ℝ := (det_cost_exists E).choose

theorem detCost_ge : 1 ≤ detCost E := (det_cost_exists E).choose_spec.1

private theorem sqrt_abs_approx (y : ℝ) : |Real.sqrt |y| - 1| ≤ |y - 1| := by
  have hs := Real.sqrt_nonneg |y|
  calc
    _ ≤ |Real.sqrt |y| - 1| * (Real.sqrt |y| + 1) :=
      le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_left hs)
    _ = abs (|y| - 1) := by
      have hsq : (Real.sqrt |y| - 1) * (Real.sqrt |y| + 1) = |y| - 1 := by
        nlinarith [Real.sq_sqrt (abs_nonneg y)]
      rw [← hsq, abs_mul, abs_of_nonneg (add_nonneg hs zero_le_one)]
    _ ≤ _ := by simpa using abs_abs_sub_abs_le_abs_sub y (1 : ℝ)

def jacobianCost (r : ℕ) : ℝ :=
  r.factorial * (cost r + 1) * 2^r + cost r + detCost E

theorem jacobianCost_ge (r : ℕ) : 1 ≤ jacobianCost E r := by
  have hc := cost_nonneg r
  exact (detCost_ge E).trans (le_add_of_nonneg_left (by positivity))

variable {E} {r n : ℕ} {g h u : E → E} {x : E} {a b : ℝ}

theorem det_dist (L : E →L[ℝ] E) (he : ‖L - ContinuousLinearMap.id ℝ E‖ ≤ b)
    (hb : b ≤ 1) :
    |L.det - 1| ≤ detCost E * b := by
  have h1 := (det_cost_exists E).choose_spec.2 L (he.trans hb)
  exact h1.trans (mul_le_mul_of_nonneg_left he (zero_le_one.trans (detCost_ge E)))

theorem half_det_dist (hr : 1 ≤ r) (hh : ContDiff ℝ r h) (k : At (h - id) r x b)
    (hb : b ≤ 1) :
    |Real.sqrt |(fderiv ℝ h x).det| - 1| ≤ detCost E * b := by
  refine (sqrt_abs_approx _).trans (det_dist _ ?_ hb)
  have hi := k 1 hr
  have hd := (lower hh hr).differentiable (by simp)
  rwa [norm_iteratedFDeriv_one, fderiv_sub (hd x) differentiableAt_id, fderiv_id] at hi

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem conjugation_split (he : Function.LeftInverse g h) (u : E → E) :
    g ∘ (id + u) ∘ h - id =
      u ∘ h + ((g - id) ∘ (id + u) - (g - id)) ∘ h := by
  funext y
  simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, id_eq, he y]
  abel

omit [FiniteDimensional ℝ E] in
theorem conjugation_displacement_error (hg : ContDiff ℝ (r+1 : ℕ) g)
    (hh : ContDiff ℝ r h) (hu : ContDiff ℝ r u)
    (q : Size (g - id) (r+1) b) (k : At (h - id) r x b) (j : At u r (h x) a)
    (hb : b ≤ 1) (ha : a ≤ 1) :
    At (((g - id) ∘ (id + u) - (g - id)) ∘ h) r x
      (r.factorial * (cost r + 1) * 2^r * b * a) := by
  have hd : ContDiff ℝ (r+1 : ℕ) (g - id) := hg.sub contDiff_id
  have hd' := lower hd (Nat.le_succ r)
  have hu' : ContDiff ℝ r (id + u) := contDiff_id.add hu
  have hq : Size (fderiv ℝ (g - id)) r b := fun y => (q y).next
  have hj : At (id + u - id) r (h x) a := by rwa [add_sub_cancel_left]
  have hc : ContDiff ℝ r ((g - id) ∘ (id + u) - (g - id)) := (hd'.comp hu').sub hd'
  have he := at_comp hc hh (drift_at hd hu' hq hj ha) (k.mono le_rfl hb)
  exact he.mono le_rfl (le_of_eq (by rw [show (1:ℝ) + 1 = 2 by norm_num]; ring))

omit [FiniteDimensional ℝ E] in
/-- Before inserting the half Jacobian, the error depends only on the order. -/
theorem conjugation_jet (hn : n ≤ r) (hg : ContDiff ℝ (r+1 : ℕ) g)
    (hh : ContDiff ℝ r h) (hu : ContDiff ℝ r u) (he : Function.LeftInverse g h)
    (q : Size (g - id) (r+1) b) (k : At (h - id) r x b) (j : At u r (h x) a)
    (hb : b ≤ 1) (ha : a ≤ 1) :
    ‖iteratedFDeriv ℝ n (g ∘ (id + u) ∘ h - id) x - iteratedFDeriv ℝ n u (h x)‖ ≤
      (r.factorial * (cost r + 1) * 2^r + cost r) * b * a := by
  have ht := conjugation_displacement_error hg hh hu q k j hb ha n hn
  have hmain := composition_error (lower hu hn) (lower hh hn) j.nonneg
    (fun i _ hi => j i (hi.trans hn)) (k.mono hn le_rfl) (k.mono (by omega) hb)
  have hd : ContDiff ℝ n (g - id) :=
    (lower hg (hn.trans (Nat.le_succ r))).sub contDiff_id
  have hf : ContDiff ℝ n (id + u) := contDiff_id.add (lower hu hn)
  have hc : ContDiff ℝ n (((g - id) ∘ (id + u) - (g - id)) ∘ h) :=
    ((hd.comp hf).sub hd).comp (lower hh hn)
  rw [conjugation_split he, iteratedFDeriv_add (lower (hu.comp hh) hn) hc, Pi.add_apply,
    add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add hmain ht).trans ?_)
  have hle := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_mono hn) j.nonneg) k.nonneg
  refine (add_le_add_left hle _).trans (le_of_eq ?_)
  ring

/-- Equation (8) with pointwise control of the moving jet and inverse
jet. The only uniform bound needed is on the forward chart. -/
theorem halfJacobian_at (hr : 1 ≤ r) (hn : n ≤ r) (hg : ContDiff ℝ (r+1 : ℕ) g)
    (hh : ContDiff ℝ r h) (hu : ContDiff ℝ r u) (he : Function.LeftInverse g h)
    (q : Size (g - id) (r+1) b) (k : At (h - id) r x b) (j : At u r (h x) a)
    (hb : b ≤ 1) (ha : a ≤ 1) :
    ‖iteratedFDeriv ℝ n (g ∘ (id + u) ∘ h - id) x -
      Real.sqrt |(fderiv ℝ h x).det| • iteratedFDeriv ℝ n u (h x)‖ ≤
      jacobianCost E r * b * a := by
  have hmain := conjugation_jet hn hg hh hu he q k j hb ha
  have ht := half_det_dist hr hh k hb
  let t := Real.sqrt |(fderiv ℝ h x).det|
  let w := iteratedFDeriv ℝ n u (h x)
  have hwo : ‖w - t • w‖ ≤ detCost E * b * a := by
    have ht' : t • w - w = (t - 1) • w := by rw [sub_smul, one_smul]
    rw [norm_sub_rev, ht', norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ht (j n hn) (norm_nonneg _) ((abs_nonneg _).trans ht)
  refine (norm_sub_le_norm_sub_add_norm_sub _ w _).trans ((add_le_add hmain hwo).trans ?_)
  exact le_of_eq (by unfold jacobianCost; ring)

/-- The uniform estimate (8) on all orders up to r. -/
theorem halfJacobian (hr : 1 ≤ r) (hn : n ≤ r) (hg : ContDiff ℝ (r+1 : ℕ) g)
    (hh : ContDiff ℝ r h) (hu : ContDiff ℝ r u) (he : Function.LeftInverse g h)
    (q : Size (g - id) (r+1) b) (k : Size (h - id) r b) (j : Size u r a)
    (hb : b ≤ 1) (ha : a ≤ 1) (x : E) :
    ‖iteratedFDeriv ℝ n (g ∘ (id + u) ∘ h - id) x -
      Real.sqrt |(fderiv ℝ h x).det| • iteratedFDeriv ℝ n u (h x)‖ ≤
      jacobianCost E r * b * a :=
  halfJacobian_at hr hn hg hh hu he q (k x) (j _) hb ha

end Critical.Calculus
