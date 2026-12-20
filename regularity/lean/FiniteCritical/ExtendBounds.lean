import FiniteCritical.ExtendCore

/-!
# Derivative estimates off the exceptional set and on a support ball
A descending induction applies the mean-value inequality to each derivative.
The same estimate with a nearest exterior point gives the required powers
of the depth. This uses no differentiability of a distance function.
-/

noncomputable section
namespace Critical.Extend
open Set Metric Filter
open Critical.Overlap
open FiniteOrderTools
open scoped Topology

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Set X} {w : X → Y} {r j : ℕ} {x y : X} {A R : ℝ}

/-- Recover all lower derivatives on a ball from the top derivative on
that same ball, given vanishing jets at its center. -/
theorem jets_ball (hc : ContDiff ℝ r w) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hz : ∀ j ≤ r, iteratedFDeriv ℝ j w y = 0)
    (ht : ∀ x ∈ closedBall y R, ‖iteratedFDeriv ℝ r w x‖ ≤ A) :
    ∀ j ≤ r, ∀ x ∈ closedBall y R, ‖iteratedFDeriv ℝ j w x‖ ≤ A * R^(r-j) := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => simpa using ht
  | of_succ j hj ih =>
    intro x hx
    have hd : Differentiable ℝ (iteratedFDeriv ℝ j w) :=
      hc.differentiable_iteratedFDeriv (by exact_mod_cast (show j < r by omega))
    have hb (z : X) (he : z ∈ closedBall y R) :
        ‖fderiv ℝ (iteratedFDeriv ℝ j w) z‖ ≤ A * R^(r-(j+1)) := by
      rw [norm_fderiv_iteratedFDeriv]
      exact ih z he
    have hm := (convex_closedBall y R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd z) hb (mem_closedBall_self hR) hx
    rw [hz j (by omega),sub_zero,← dist_eq_norm] at hm
    refine hm.trans ((mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) (by positivity)).trans_eq ?_)
    rw [mul_assoc,← pow_succ, show r-(j+1)+1=r-j by omega]

theorem jets_depth [ProperSpace X] (hE : IsOpen E) (hne : Eᶜ.Nonempty)
    (hc : ContDiff ℝ r w) (hz : ZeroJets E w r)
    (hA : 0 ≤ A) (ht : ∀ x, ‖iteratedFDeriv ℝ r w x‖ ≤ A) :
    ∀ x j, j ≤ r → ‖iteratedFDeriv ℝ j w x‖ ≤ A * depth E x ^ (r-j) := by
  intro x j hj
  obtain ⟨y,hy,hd⟩ := hE.isClosed_compl.exists_infDist_eq_dist hne x
  exact jets_ball hc hA (depth_nonneg E x) (hz y hy) (fun z _ => ht z) j hj x
    (mem_closedBall.mpr hd.ge)

theorem Little.all (h : Little E w r) (hz : ZeroJets E w r) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ x, depth E x < δ → ∀ j ≤ r, ‖iteratedFDeriv ℝ j w x‖ ≤ η * depth E x ^ (r-j) := by
  intro η hη
  obtain ⟨δ,hδ,hd⟩ := h η hη
  refine ⟨δ,hδ,?_⟩
  intro x hx j hj
  by_cases he : x ∈ E
  · exact hd x he hx j hj
  · rw [hz x he j hj,norm_zero]
    exact mul_nonneg hη.le (pow_nonneg (depth_nonneg E x) _)

/-- It suffices to bound the top derivative only in the open set. -/
theorem flat [ProperSpace X] {u : X → X} (hE : IsOpen E) (hne : Eᶜ.Nonempty)
    (hc : ContDiffOn ℝ r u E) (hout : ∀ x, x ∉ E → u x = 0) (h : Little E u r)
    (hA : 0 ≤ A) (ht : ∀ x ∈ E, ‖iteratedFDeriv ℝ r u x‖ ≤ A) :
    Flat E u r A := by
  obtain ⟨hu,hz⟩ := extend hE hc hout h
  refine ⟨hu,hA,hz,jets_depth hE hne hu hz hA ?_,h.all hz⟩
  intro x
  by_cases hx : x ∈ E
  · exact ht x hx
  · rw [hz x hx r le_rfl,norm_zero]
    exact hA

theorem flat_of_size [ProperSpace X] {u : X → X} (hE : IsOpen E) (hne : Eᶜ.Nonempty)
    (hc : ContDiffOn ℝ r u E) (hout : ∀ x, x ∉ E → u x = 0) (h : Little E u r)
    (hb : Rapid.Size u r A) :
    Flat E u r A :=
  flat hE hne hc hout h (hb 0).nonneg (fun x _ => hb x r le_rfl)

/-- Every exterior point of a closed support ball has zero jets in all
orders, without any auxiliary estimate. -/
theorem zero_outside_ball (hout : ∀ x, x ∉ closedBall (0:X) R → w x = 0)
    (hy : y ∉ closedBall (0:X) R) (j : ℕ) : iteratedFDeriv ℝ j w y = 0 := by
  by_contra he
  have hs : Function.support w ⊆ closedBall (0:X) R := by
    intro z hz
    exact Classical.byContradiction fun h => hz (hout z h)
  have hm : y ∈ Function.support (iteratedFDeriv ℝ j w) := he
  exact hy (closure_minimal hs isClosed_closedBall (support_iteratedFDeriv_subset j hm))

omit [NormedSpace ℝ X] in
theorem nonempty_compl_of_bounded [Nontrivial X] [NormedSpace ℝ X]
    (hE : E ⊆ closedBall (0:X) R) : Eᶜ.Nonempty := by
  obtain ⟨y,hy⟩ := NormedSpace.exists_lt_norm ℝ X R
  exact ⟨y,fun h => (not_le.mpr hy) (mem_closedBall_zero_iff.mp (hE h))⟩

theorem exterior_unit [Nontrivial X] (hx : ‖x‖ ≤ 1) :
    ∃ y : X, ‖y‖ = 1 ∧ dist x y ≤ 1 := by
  by_cases h : x = 0
  · obtain ⟨y,hy⟩ := exists_norm_eq X (show (0:ℝ) ≤ 1 from zero_le_one)
    exact ⟨y,hy,by rw [h,dist_zero_left,hy]⟩
  have h0 := norm_pos_iff.mpr h
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by
    rw [show y = ‖x‖⁻¹ • x from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr h0).le,
      inv_mul_cancel₀ h0.ne']
  have he : (‖x‖-1) • y = x-y := by
    rw [sub_smul,one_smul,show ‖x‖ • y = x from smul_inv_smul₀ h0.ne' _]
  refine ⟨y,hy,?_⟩
  rw [dist_eq_norm,← he,norm_smul,hy,mul_one,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hx)]
  linarith

/-- Compact support strictly inside the unit ball gives a lower-order estimate
with no loss, by using a nearby unit vector as the exterior point. -/
theorem size_of_top [Nontrivial X] (hR : R < 1) (hc : ContDiff ℝ r w)
    (hout : ∀ x, x ∉ closedBall (0:X) R → w x = 0)
    (ht : ∀ x, ‖iteratedFDeriv ℝ r w x‖ ≤ A) : Rapid.Size w r A := by
  have hA := (norm_nonneg _).trans (ht 0)
  intro x j hj
  by_cases hx : x ∈ closedBall (0:X) R
  · obtain ⟨y,hy,hd⟩ := exterior_unit ((mem_closedBall_zero_iff.mp hx).trans hR.le)
    have he : y ∉ closedBall (0:X) R := by rw [mem_closedBall_zero_iff,hy]; exact not_le.mpr hR
    have h := jets_ball hc hA zero_le_one (fun i _ => zero_outside_ball hout he i)
      (fun z _ => ht z) j hj x (mem_closedBall.mpr hd)
    simpa using h
  · rw [zero_outside_ball hout hx j,norm_zero]
    exact hA

end Critical.Extend
