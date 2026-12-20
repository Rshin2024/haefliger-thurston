import Gap.LData

/-! # The real Hilbert-space representative of a scalar test input -/

noncomputable section
namespace Gap.Local
open MeasureTheory Filter

/-- The support hypothesis on the continuous input passes to the Hilbert
representative as an almost-everywhere assertion. -/
theorem input {f : ℝ → ℝ} (hf : Continuous f) (hs : SmallInput f) :
    ∃ x : H, ⇑x =ᵐ[volume] f ∧ Inside x := by
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-3 : ℝ)) (b := 3))
    intro t ht
    exact abs_le.mp (le_of_not_gt (fun h => ht (hs t h)))
  have h := hf.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc
  refine ⟨h.toLp f, h.coeFn_toLp, ?_⟩
  filter_upwards [h.coeFn_toLp] with t ht ha
  exact ht.trans (hs t ha)

/-- Both sides of the norm comparison are genuine finite integrals on
any measurable representative of the class. -/
theorem norm_sq {x : H} {f : ℝ → ℝ} (hx : ⇑x =ᵐ[volume] f) :
    Integrable (fun t => f t ^ 2) ∧ (∫ t, f t ^ 2) = ‖x‖ ^ 2 := by
  have eq : (fun t => x t ^ 2) =ᵐ[volume] (fun t => f t ^ 2) :=
    hx.mono fun _ h => congrArg (fun z : ℝ => z^2) h
  refine ⟨(Lp.memLp x).integrable_sq.congr eq, ?_⟩
  rw [← integral_congr_ae eq, ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, sq]

end Gap.Local
