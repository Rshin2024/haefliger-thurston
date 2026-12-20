import FiniteCritical.OverlapProduct

/-!
# Quantitative transport, with a finite admissible ratio

Only the input threshold and the norms of the moving letters depend on
the width N.  The output coefficient is fixed before any choice of actors.
-/

noncomputable section
namespace Critical.Overlap
open Set Metric Equiv Filter FiniteOrderTools.Rapid
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {I : Type*} {N r M : ℕ} {K θ C R ε : ℝ}

def movingCost (N r M : ℕ) (K C : ℝ) := wordFactor N r * (coarseCost r M K * C)

lemma movingCost_nonneg (N r M : ℕ) (hk : 1 ≤ K) (hc : 0 ≤ C) :
    0 ≤ movingCost N r M K C :=
  mul_nonneg (wordFactor_pos _ _).le (mul_nonneg (coarseCost_nonneg _ _ hk) hc)

structure Budget (N r M : ℕ) (K C ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  inverse : 2 * Calculus.cost r * (jetCost r K * (C*ε) * M) ≤ 1
  moved : coarseCost r M K * (C*ε) ≤ 1
  product : wordFactor N r * (coarseCost r M K * (C*ε)) ≤ 1
  safe : Safe N r 2 C ε 3 K

private lemma eventually_small (a : ℝ) : ∀ᶠ t in 𝓝 (0:ℝ), a*t ≤ 1 := by
  have h : Tendsto (fun t : ℝ => a*t) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_id (x := 𝓝 (0:ℝ))).const_mul a
  exact h.eventually_le_const zero_lt_one

theorem budget_exists (N r M : ℕ) (hk : 1 ≤ K) (hc : 0 ≤ C) :
    ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ d → Budget N r M K C ε := by
  have hk' : 0 ≤ K := zero_le_one.trans hk
  have hl : 0 < movementLimit N r 2 C 3 K :=
    movementLimit_pos _ _ (by norm_num) hc (by norm_num) hk'
  have h : ∀ᶠ ε in 𝓝 (0:ℝ), 0 ≤ ε → Budget N r M K C ε := by
    filter_upwards [eventually_small (2 * Calculus.cost r * jetCost r K * M * C),
      eventually_small (coarseCost r M K * C),
      eventually_small (movingCost N r M K C), ge_mem_nhds hl] with ε hi hm hp hl' he
    exact ⟨he,by linarith only [hi],by linarith only [hm],
      by unfold movingCost at hp; linarith only [hp],
      safe_of_small (by norm_num) hc he (by norm_num) hk' hl'⟩
  obtain ⟨d,hd,hu⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨d/2, by positivity, fun ε he hε => hu ?_ he⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg he]
  linarith

variable [Nontrivial X] [CompleteSpace X] [NeZero N]
    {g : Fin N → Perm X} {E : Set X} {H : Perm X}
    {P : Grid I (enlarge g E) r M K} {p : I → Fin N → ℝ}

/-- The high-derivative transport with exactly the data supplied by (12)
and (14). The output word represents H Φ⁻¹ in the discrete group. -/
theorem transport_given_grid (a : Actors g r R) (hr : 1 ≤ r) (hc : 0 ≤ C)
    (B : Budget N r M K C ε) (hu : E ⊆ closedBall (0:X) (5/8))
    (hh : Flat E ((H : X → X) - id) r (C*ε)) (w : Weights P g p θ) :
    ∃ Φ : Perm X, Small r 1 ((overlapCost r K * C) * θ * ε) Φ ∧
      Word.Rep (Small r 1 (movingCost N r M K C * ε)) (actorList g) (2*N) (H * Φ⁻¹) := by
  have hO := unit_compl_nonempty (a.enlarged_unit hu)
  have he := subset_enlarge g E
  have hD := depth_unit_le (hu.trans (closedBall_subset_closedBall (by norm_num)))
  obtain ⟨Q,z⟩ := rows_exist w hr he hO hh B.inverse
  have ha := mul_nonneg (coarseCost_nonneg r M P.constant) hh.nonneg
  have ht := z.transport_small w a he hO hh hu B.moved
  have hp := path_unit ha B.product ht
  refine ⟨path g Q (Fin.last N), z.final_size w a hr hc B.nonneg hh hO hD B.safe B.moved hp, ?_⟩
  have hx := ratio_small z.start ha B.product (z.fragment_small w he hO hh hu) ht
  rw [z.finish w he hh (H := H) rfl] at hx
  rw [movingCost,mul_assoc, mul_assoc]
  exact hx

end Critical.Overlap
