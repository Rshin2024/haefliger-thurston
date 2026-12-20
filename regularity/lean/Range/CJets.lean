import Range.CData

/-! Spatial jet bounds for an affine simplex after right normalization. -/

noncomputable section
namespace HTRange.C
open FiniteTransport Equiv Metric Critical.Component
open scoped Topology

variable {n r k : ℕ}

private def jetRatio (x : XObj n r Set.univ k) (u : Δ k × Δ k) : Perm (E n) :=
  x.val.val u.1 * (x.val.val u.2)⁻¹

private def jetDisp (x : XObj n r Set.univ k) (u : Δ k × Δ k) : E n → E n :=
  (jetRatio x u : E n → E n) - id

private theorem jetFamily (x : XObj n r Set.univ k) : Family r (jetRatio x) :=
  (x.val.regular.precomp continuous_fst).mul (x.val.regular.precomp continuous_snd).inv

/-- The same constant controls the displacements at all parameter pairs and orders. -/
private theorem jetBound (x : XObj n r Set.univ k) :
    ∃ M : ℝ, 0 < M ∧ ∀ j ≤ r, ∀ u y, ‖iteratedFDeriv ℝ j (jetDisp x u) y‖ ≤ M := by
  have h := jetFamily x
  obtain ⟨R,hR⟩ := h.support
  let K : Set ((Δ k × Δ k) × E n) := Set.univ ×ˢ closedBall 0 R
  have hk : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  have hb (i : Fin (r+1)) : ∃ M : ℝ, ∀ p ∈ K,
      ‖iteratedFDeriv ℝ i.val (jetDisp x p.1) p.2‖ ≤ M := by
    have hc : Continuous (fun p : (Δ k × Δ k) × E n =>
        iteratedFDeriv ℝ i.val (jetDisp x p.1) p.2) :=
      h.displacement.joint i.val (Nat.le_of_lt_succ i.isLt)
    exact hk.exists_bound_of_continuousOn hc.continuousOn
  choose C hC using hb
  obtain ⟨M,hM⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro j hj u y
  by_cases hy : y ∈ closedBall (0 : E n) R
  · let i : Fin (r+1) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (hC i (u,y) ⟨Set.mem_univ _,hy⟩).trans
      ((hM (Set.mem_range_self i)).trans (le_max_right ..))
  · have e : jetDisp x u =ᶠ[𝓝 y] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      change jetRatio x u z - z = 0
      exact sub_eq_zero.mpr (hR u z hz)
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ e j).eq_of_nhds, iteratedFDeriv_zero,
      Pi.zero_apply, norm_zero]
    exact zero_le_one.trans (le_max_left ..)

/-- Keep the point of normalization fixed when expanding the affine difference. -/
private theorem jetExpansion (x : XObj n r Set.univ k) (ha : AffinePlot x) (a b : Δ k) :
    jetDisp x (b,a) =
      ∑ i, (b.val i - a.val i) • jetDisp x (stdSimplex.vertex i,a) := by
  funext y
  rw [Finset.sum_apply]
  let z := (x.val.val a).symm y
  change x.val.val b z - y =
    ∑ i, (b.val i - a.val i) • (x.val.val (stdSimplex.vertex i) z - y)
  have hz : (∑ i, a.val i • x.val.val (stdSimplex.vertex i) z) = y :=
    (ha a z).symm.trans ((x.val.val a).apply_symm_apply y)
  rw [ha b z]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, a.property.2,
    b.property.2, sub_self, zero_smul, sub_zero]
  simp only [sub_smul, Finset.sum_sub_distrib, hz]

theorem affine_jet (x : XObj n r Set.univ k) (ha : AffinePlot x) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : Δ k, ∀ (j : ℕ), j ≤ r → ∀ y : E n,
      ‖iteratedFDeriv ℝ j (((x.val.val b * (x.val.val a)⁻¹ : Perm (E n)) : E n → E n) - id) y‖ ≤
        C * dist b a := by
  obtain ⟨M, hM, hbound⟩ := jetBound x
  refine ⟨((k+1 : ℕ) : ℝ) * M, by positivity, ?_⟩
  intro a b j hj y
  have hreg (i : Fin (k+1)) : ContDiff ℝ j (jetDisp x (stdSimplex.vertex i,a)) :=
    Critical.Calculus.lower ((jetFamily x).displacement.regular _) hj
  change ‖iteratedFDeriv ℝ j (jetDisp x (b,a)) y‖ ≤ _
  rw [jetExpansion x ha a b,
    iteratedFDeriv_sum_apply (f := fun i : Fin (k+1) =>
      (b.val i - a.val i) • jetDisp x (stdSimplex.vertex i,a))
      (fun i _ => ((hreg i).const_smul (b.val i - a.val i)).contDiffAt)]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _i : Fin (k+1), dist b a * M := by
      apply Finset.sum_le_sum
      intro i _
      rw [iteratedFDeriv_const_smul_apply (hreg i).contDiffAt, norm_smul]
      have hdist : ‖b.val i - a.val i‖ ≤ dist b a := by
        rw [← dist_eq_norm]
        exact dist_le_pi_dist b.val a.val i
      exact mul_le_mul hdist (hbound j hj _ _) (norm_nonneg _) dist_nonneg
    _ = ((k+1 : ℕ) : ℝ) * M * dist b a := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_comm (dist b a) M, mul_assoc]

end HTRange.C
