import FiniteCritical.OverlapTransport
import FiniteCritical.GridAssignment

/-!
# Choosing all constants in the high-derivative transport

The expansion threshold is chosen after the overlap tolerance.  The
output coefficient is chosen even before the tolerance.  All other bounds
can depend on the actual finite family but are fixed before the input.
-/

noncomputable section
namespace Critical.Overlap
open Set Metric Equiv MeasureTheory
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [ν.IsAddHaarMeasure]
    {r : ℕ} {C R : ℝ}

/-- The conclusion including all choices up to the supply of expanding
families of small smooth transformations. -/
theorem assigned_transport (hr : 1 ≤ r) (hc : 0 ≤ C) (R : ℝ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ θ : ℝ, 0 < θ →
    ∃ L : ℝ, 1 < L ∧
    ∀ (N : ℕ) [NeZero N] (g : Fin N → Perm X) (v₀ : ℝ), 0 < v₀ →
      Actors g r R → Cover.Expands ν (fun i => ⇑(g i)) L v₀ →
      ∃ δ W d : ℝ, 0 < δ ∧ 1 ≤ W ∧ 0 < d ∧
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ d →
        ∀ E : Set X, IsOpen E → E ⊆ closedBall 0 (5/8) → ν E ≤ ENNReal.ofReal δ →
        ∀ H : Perm X, Flat E ((H : X → X) - id) r (C*ε) →
          ∃ Φ : Perm X, Small r 1 (U * θ * ε) Φ ∧
            Word.Rep (Small r 1 (W * ε)) (actorList g) (2*N) (H * Φ⁻¹) := by
  let := FiniteDimensional.complete ℝ X
  obtain ⟨M,K,hK,chooseL⟩ := GridBuild.exists_assigned_enlargement ν r
  refine ⟨overlapCost r K * C,mul_nonneg (overlapCost_nonneg r hK) hc,fun θ hθ => ?_⟩
  obtain ⟨L,hL,assign⟩ := chooseL θ hθ
  refine ⟨L,hL,?_⟩
  intro N _ g v₀ hv a hex
  have hf := fun i => (a.fixed i).regular.differentiable (by simp)
  have hb := fun i => (a.fixed i).back.differentiable (by simp)
  obtain ⟨δ,hδ,hass⟩ := assign N g v₀ hv hex (a.bilip hr) hf hb a.moves
  obtain ⟨d,hd,hbud⟩ := budget_exists N r M hK hc
  refine ⟨δ,max 1 (movingCost N r M K C),d,hδ,le_max_left ..,hd,?_⟩
  intro ε he hl E hE hunit hvol H hh
  obtain ⟨I,P,_,p,w⟩ := hass E hE hunit hvol
  obtain ⟨Φ,hΦ,hw⟩ := transport_given_grid a hr hc (hbud ε he hl) hunit hh w
  exact ⟨Φ,hΦ,hw.mono
    (fun _ b => b.mono le_rfl (mul_le_mul_of_nonneg_right (le_max_right ..) he))
    (fun _ b => b) le_rfl⟩

end Critical.Overlap

