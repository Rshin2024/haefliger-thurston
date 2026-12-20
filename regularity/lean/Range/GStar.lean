import Range.GBase
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Shrinking an image with derivative near a positive homothety

The image segment is lifted by a contraction on a ball around the
corresponding source segment. Interpolation with the homothety retains
a positive lower Lipschitz bound and a uniform bound on the radius.
-/
noncomputable section
namespace HTRange.Geo
open FiniteTransport Metric
open scoped NNReal

variable {n : ℕ} {F : E n → E n} {c : E n} {R lam η : ℝ}

private def deviation (F : E n → E n) (c : E n) (lam : ℝ) (x : E n) : E n :=
  F x - F c - lam • (x - c)

private lemma deviation_sub
    (hclose : ∀ x ∈ closedBall c R,
      ‖fderiv ℝ F x - lam • ContinuousLinearMap.id ℝ (E n)‖ ≤ η)
    (hreg : ContDiff ℝ 1 F) {x y : E n}
    (hx : x ∈ closedBall c R) (hy : y ∈ closedBall c R) :
    ‖deviation F c lam x - deviation F c lam y‖ ≤ η * ‖x-y‖ := by
  have h := (convex_closedBall c R).norm_image_sub_le_of_norm_fderiv_le'
    (fun t _ => hreg.differentiable one_ne_zero t) hclose hy hx
  have eq : deviation F c lam x - deviation F c lam y =
      F x - F y - lam • (x-y) := by
    unfold deviation
    simp only [smul_sub]
    abel
  rw [eq]
  exact h

private lemma interpolation
    (hclose : ∀ x ∈ closedBall c R,
      ‖fderiv ℝ F x - lam • ContinuousLinearMap.id ℝ (E n)‖ ≤ η)
    (hreg : ContDiff ℝ 1 F) (hl : 4 * η < lam) (hη : 0 ≤ η) (hR : 0 < R)
    (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    Set.InjOn (fun x => (1-v) • (F x - F c) + v • lam • (x-c)) (closedBall c R) ∧
    ∀ x ∈ closedBall c R, ‖(1-v) • (F x - F c) + v • lam • (x-c)‖ ≤ (lam+η)*R := by
  let G (x : E n) := (1-v) • (F x - F c) + v • lam • (x-c)
  have h0 : 0 < lam := by linarith
  have err {x y : E n} (hx : x ∈ closedBall c R) (hy : y ∈ closedBall c R) :
      ‖G x - G y - lam • (x-y)‖ ≤ η * ‖x-y‖ := by
    have eq : G x - G y - lam • (x-y) =
        (1-v) • (deviation F c lam x - deviation F c lam y) := by
      unfold G deviation
      module
    rw [eq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hv.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hv.1)).trans
      (deviation_sub hclose hreg hx hy)
  constructor
  · intro x hx y hy he
    change G x = G y at he
    have h := err hx hy
    rw [he, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg h0.le] at h
    by_contra hne
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right (by linarith) (norm_sub_pos_iff.mpr hne))
  · intro x hx
    change ‖G x‖ ≤ _
    have hc : G c = 0 := by simp [G]
    have h := err hx (mem_closedBall_self hR.le)
    rw [hc, sub_zero] at h
    have ht := norm_sub_norm_le (G x) (lam • (x-c))
    rw [norm_smul, Real.norm_of_nonneg h0.le] at ht
    rw [mem_closedBall, dist_eq_norm] at hx
    linarith [mul_le_mul_of_nonneg_left hx (add_nonneg h0.le hη)]

theorem interp_inj
    (hclose : ∀ x ∈ closedBall c R,
      ‖fderiv ℝ F x - lam • ContinuousLinearMap.id ℝ (E n)‖ ≤ η)
    (hreg : ContDiff ℝ 1 F) (hl : 4 * η < lam) (hη : 0 ≤ η) (hR : 0 < R)
    (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    Set.InjOn (fun x => (1-v) • (F x - F c) + v • lam • (x-c)) (closedBall c R) :=
  (interpolation hclose hreg hl hη hR v hv).1

theorem interp_norm
    (hclose : ∀ x ∈ closedBall c R,
      ‖fderiv ℝ F x - lam • ContinuousLinearMap.id ℝ (E n)‖ ≤ η)
    (hreg : ContDiff ℝ 1 F) (hl : 4 * η < lam) (hη : 0 ≤ η) (hR : 0 < R)
    (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) (x : E n) (hx : x ∈ closedBall c R) :
    ‖(1-v) • (F x - F c) + v • lam • (x-c)‖ ≤ (lam+η)*R :=
  (interpolation hclose hreg hl hη hR v hv).2 x hx

private lemma fixed_closedBall {y : E n} {ρ K : ℝ} (hρ : 0 ≤ ρ)
    (hK : 0 ≤ K) (hK' : K < 1)
    (T : E n → E n) (hm : Set.MapsTo T (closedBall y ρ) (closedBall y ρ))
    (ht : ∀ x ∈ closedBall y ρ, ∀ z ∈ closedBall y ρ,
      ‖T x - T z‖ ≤ K * ‖x-z‖) :
    ∃ z ∈ closedBall y ρ, T z = z := by
  let k : ℝ≥0 := ⟨K,hK⟩
  have hc : ContractingWith k (hm.restrict T _ _) := by
    refine ⟨NNReal.coe_lt_coe.mp hK', LipschitzWith.of_dist_le_mul ?_⟩
    intro a b
    change dist (T a.val) (T b.val) ≤ K * dist a.val b.val
    rw [dist_eq_norm, dist_eq_norm]
    exact ht _ a.property _ b.property
  obtain ⟨z,hz,hfix,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm hc (mem_closedBall_self hρ) (edist_ne_top _ _)
  exact ⟨z,hz,hfix⟩

/-- Every radial segment from the center image lies in the image of the closed ball. -/
theorem shrink_image
    (hclose : ∀ x ∈ closedBall c R,
      ‖fderiv ℝ F x - lam • ContinuousLinearMap.id ℝ (E n)‖ ≤ η)
    (hreg : ContDiff ℝ 1 F) (hl : 4 * η < lam) (hη : 0 ≤ η) (hR : 0 < R)
    (x : E n) (hx : x ∈ closedBall c R) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    F c + s • (F x - F c) ∈ F '' closedBall c R := by
  let y := c + s • (x-c)
  let ρ := (1-s)*R
  let B := deviation F c lam
  let T (z : E n) := y + lam⁻¹ • (s • B x - B z)
  have h0 : 0 < lam := by linarith
  have hs' := sub_nonneg.mpr hs.2
  have hρ : 0 ≤ ρ := mul_nonneg hs' hR.le
  have hxc : ‖x-c‖ ≤ R := by rwa [mem_closedBall, dist_eq_norm] at hx
  have hyc : ‖y-c‖ ≤ s*R := by
    rw [show y-c = s • (x-c) from add_sub_cancel_left _ _, norm_smul,
      Real.norm_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_left hxc hs.1
  have hxy : ‖x-y‖ ≤ ρ := by
    have e : x-y = (1-s) • (x-c) := by
      rw [sub_smul, one_smul]
      unfold y
      abel
    rw [e, norm_smul, Real.norm_of_nonneg hs']
    exact mul_le_mul_of_nonneg_left hxc hs'
  have sub : closedBall y ρ ⊆ closedBall c R := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    have h := norm_sub_le (z-y) (c-y)
    rw [sub_sub_sub_cancel_right, norm_sub_rev c y] at h
    unfold ρ at hz
    linarith only [hz,hyc,h]
  have hbx : ‖B x‖ ≤ η * R := by
    have h := deviation_sub hclose hreg hx (mem_closedBall_self hR.le)
    have e : deviation F c lam c = 0 := by simp [deviation]
    rw [e, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hxc hη)
  have hsx : ‖s • B x - B x‖ ≤ η * ρ := by
    rw [norm_sub_rev]
    rw [show B x - s • B x = (1-s) • B x by rw [sub_smul,one_smul],
        norm_smul, Real.norm_of_nonneg hs']
    exact (mul_le_mul_of_nonneg_left hbx hs').trans_eq (by unfold ρ; ring)
  have hm : Set.MapsTo T (closedBall y ρ) (closedBall y ρ) := by
    intro z hz
    have hxz : ‖x-z‖ ≤ 2 * ρ := by
      have h := norm_sub_le (x-y) (z-y)
      rw [sub_sub_sub_cancel_right] at h
      rw [mem_closedBall,dist_eq_norm] at hz
      linarith only [h,hxy,hz]
    have hdiff : ‖B x - B z‖ ≤ η * (2*ρ) :=
      (deviation_sub hclose hreg hx (sub hz)).trans (mul_le_mul_of_nonneg_left hxz hη)
    rw [mem_closedBall, dist_eq_norm]
    unfold T
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h0.le),
      inv_mul_le_iff₀ h0]
    have h := norm_sub_le (s • B x - B x) (B z - B x)
    rw [sub_sub_sub_cancel_right, norm_sub_rev (B z) (B x)] at h
    linarith only [h, hsx, hdiff, mul_le_mul_of_nonneg_right hl.le hρ, mul_nonneg hη hρ]
  have ht (u : E n) (hu : u ∈ closedBall y ρ) (v : E n) (hv : v ∈ closedBall y ρ) :
      ‖T u - T v‖ ≤ (lam⁻¹ * η) * ‖u-v‖ := by
    unfold T
    rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h0.le), norm_sub_rev (B v) (B u),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (deviation_sub hclose hreg (sub hu) (sub hv))
      (inv_nonneg.mpr h0.le)
  have hk : lam⁻¹ * η < 1 := (inv_mul_lt_iff₀ h0).mpr (by linarith)
  obtain ⟨z,hz,hfix⟩ := fixed_closedBall hρ (mul_nonneg (inv_nonneg.mpr h0.le) hη)
    hk T hm ht
  refine ⟨z, sub hz, ?_⟩
  have hz' : lam • (z-y) = s • B x - B z := by
    have he : z-y = lam⁻¹ • (s • B x - B z) := by
      exact (congrArg (fun w => w-y) hfix.symm).trans (add_sub_cancel_left _ _)
    rw [he, smul_inv_smul₀ h0.ne']
  have he : F z = F c + B z + lam • (z-c) := by
    unfold B deviation
    abel
  have hseg : y-c = s • (x-c) := add_sub_cancel_left _ _
  rw [he, show z-c = z-y+(y-c) by abel, smul_add, hz', hseg, smul_comm lam s]
  have hsB : s • B x = s • (F x - F c) - s • lam • (x-c) :=
    smul_sub _ _ _
  rw [hsB]
  abel

end HTRange.Geo
