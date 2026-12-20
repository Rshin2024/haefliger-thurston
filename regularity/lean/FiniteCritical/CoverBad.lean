import FiniteCritical.CoverSignal

/-! The exceptional region in the concentration argument, including the order
of the choices: fix the target amplitude and volume before the field and scale.
-/

namespace Critical.Cover
open Set Metric MeasureTheory
open scoped ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure] {a v : ℝ}

/-- Given a target level multiplier and volume, fix one L² threshold for
every continuous nonnegative signal supported in the half ball. -/
theorem bad_threshold (ha : 0 < a) (hv : 0 < v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε →
      ∀ g : E → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
      (∀ x ∉ closedBall 0 (1/2), g x = 0) →
      (∫ x, g x ^ 2 ∂ν) ≤ 4 * (δ * ε)^2 →
      bad ν g (a*ε) ⊆ closedBall 0 (5/8) ∧
      ν (bad ν g (a*ε)) ≤ ENNReal.ofReal v ∧
      (∀ x ∉ bad ν g (a*ε), g x ≤ a*ε) ∧
      (∀ (c : E) (R : ℝ), 0 < R → (∃ y ∈ ball c R, y ∉ bad ν g (a*ε)) →
        (∫ z in ball c R, g z ∂ν) ≤ a*ε * ν.real (ball c R)) := by
  let K := closedBall (0:E) (1/2)
  let A := 4 + ν.real K
  have hA : 0 < A := add_pos_of_pos_of_nonneg (by norm_num) measureReal_nonneg
  let P := (3 : ℝ) ^ Module.finrank ℝ E
  have hp : 0 < P := by unfold P; positivity
  let V := ν.real (ball (0:E) (1/16))
  have hV : 0 < V := ball_real_pos ν _ (by norm_num)
  let d := min V (v/P)
  have hd : 0 < d := lt_min hV (div_pos hv hp)
  let δ := a*d/A
  have hδ : 0 < δ := div_pos (mul_pos ha hd) hA
  refine ⟨δ,hδ,?_⟩
  intro ε hε g hc hn ho hsmall
  have hg : Integrable g ν := by
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) (1/2))
    intro x hx
    exact Classical.byContradiction (fun h => hx (ho x h))
  have hT : 0 < a*ε := mul_pos ha hε
  have mass_le : (∫ x, g x ∂ν) ≤ a*ε*d := by
    have hi := supported_l1 ν (isCompact_closedBall (0:E) (1/2)) hc ho
      (mul_pos hδ hε) hsmall
    change (∫ x, g x ∂ν) ≤ A * (δ*ε) at hi
    rw [← mul_assoc, show A * δ = a * d from mul_div_cancel₀ _ hA.ne'] at hi
    exact hi.trans_eq (by ring)
  have fit : (∫ x, g x ∂ν) ≤ a*ε*V :=
    mass_le.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hT.le)
  have size : P * (∫ x, g x ∂ν) / (a*ε) ≤ v := by
    refine (div_le_iff₀ hT).mpr ((mul_le_mul_of_nonneg_left mass_le hp.le).trans ?_)
    rw [mul_left_comm, mul_comm v]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hp).mp (min_le_right _ _)) hT.le
  refine ⟨?_, (bad_volume ν hg hn hT).trans (ENNReal.ofReal_le_ofReal size),
    fun _ hx => value_le_of_exterior ν hc hg hn hx, ?_⟩
  · have h := bad_support ν hg hn hT ho fit
    rwa [show (1:ℝ)/2+2*(1/16) = 5/8 by norm_num] at h
  · exact fun _ _ hR hout => integral_le_of_exterior ν hg hn hR hout

/-- Form used with the true top derivative in (7). The factor 4 is the
finite-direction jet comparison, absorbed in the choice of δ. -/
theorem exists_bad_threshold (ha : 0 < a) (hv : 0 < v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε →
      ∀ {r : ℕ} {f : E → E}, ContDiff ℝ r f →
      (∀ x ∉ closedBall 0 (1/2), f x = 0) →
      (∫ x, ‖iteratedFDeriv ℝ r f x‖ ^ 2 ∂ν) ≤ 4 * (δ * ε)^2 →
      ∃ O : Set E, IsOpen O ∧ O ⊆ closedBall 0 (5/8) ∧
        ν O ≤ ENNReal.ofReal v ∧
        (∀ x ∉ O, ‖iteratedFDeriv ℝ r f x‖ ≤ a*ε) ∧
        (∀ (c : E) (R : ℝ), 0 < R → (∃ y ∈ ball c R, y ∉ O) →
          (∫ z in ball c R, ‖iteratedFDeriv ℝ r f z‖ ∂ν) ≤ a*ε * ν.real (ball c R)) := by
  obtain ⟨δ,hδ,hbound⟩ := bad_threshold ν ha hv
  refine ⟨δ,hδ,?_⟩
  intro ε hε r f hf ho hs
  let g := fun x => ‖iteratedFDeriv ℝ r f x‖
  have hg : Continuous g := hf.continuous_iteratedFDeriv'.norm
  have hout (x : E) (hx : x ∉ closedBall 0 (1/2)) : g x = 0 := by
    have ht : tsupport f ⊆ closedBall 0 (1/2) :=
      closure_minimal (fun x h => by by_contra e; exact h (ho x e)) isClosed_closedBall
    apply norm_eq_zero.mpr
    by_contra h
    exact hx (ht (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) r (subset_closure h)))
  exact ⟨bad ν g (a*ε), isOpen_bad ν _ _, hbound ε hε g hg (fun _ => norm_nonneg _) hout hs⟩

end Critical.Cover
