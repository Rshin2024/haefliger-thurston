import FactorCutNorm

/-!
# Lower cutoff derivatives after transport

The direction slots contain the derivative of the actual transport.
A common Lipschitz and inverse Jacobian bound controls every term
with a derivative on the cutoff.
-/

noncomputable section
namespace HaefligerThurston.Factor.Coordinates
open MeasureTheory Set Metric Partitions
open scoped ContDiff

variable {I : Type*} [Fintype I] [DecidableEq I]
  {ψ : Space I → ℝ}

def cutArray (ψ : Space I → ℝ) (g : Space I → Space I)
    (T : Space I ≃ₜ Space I) (r : ℕ) (x : Space I) : Level I r :=
  WithLp.toLp 2 (fun t => cutoffError ψ g (T x) (fun i => fderiv ℝ T x (axes t i)))

variable (μ : Measure (Space I)) [μ.IsAddHaarMeasure]

lemma cut_integrable (hs : ContDiff ℝ ∞ ψ) {g : Space I → Space I}
    (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) {T : Space I ≃ₜ Space I}
    (ht : ContDiff ℝ ∞ (⇑T)) (r : ℕ) (t : Fin r → I) :
    Integrable (fun x => ‖cutArray ψ g T r x t‖^2) μ := by
  have hc := cutoff_continuous ht hg hs (axes t)
  apply square_integrable hc
  apply HasCompactSupport.intro (T.isClosedEmbedding.isCompact_preimage hk.isCompact)
  intro x hx
  have h1 : iteratedFDeriv ℝ r g (T x) = 0 := by
    by_contra hn
    exact hx (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) r (subset_tsupport _ hn))
  have h2 : iteratedFDeriv ℝ r (ψ • g) (T x) = 0 := by
    by_contra hn
    exact hx (tsupport_smul_subset_right ψ g
      (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) r (subset_tsupport _ hn)))
  simp [cutoffError,h1,h2]

theorem cut_pull (hs : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ)
    (r : ℕ) {M J : ℝ} (hJ : 0 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Space I → Space I, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ T : Space I ≃ₜ Space I, ContDiff ℝ ∞ (⇑T) → ContDiff ℝ ∞ (⇑T.symm) →
        (∀ x, ‖fderiv ℝ T x‖ ≤ M) → (∀ y, |(fderiv ℝ T.symm y).det| ≤ J) →
        (∫ x, ‖cutArray ψ g T r x‖^2 ∂μ) ≤ C * (total μ (r-1) g)^2 := by
  obtain ⟨b,_,hb⟩ := coeffs hs hk r
  let d := fun i => b (i+1)*M^r
  let L := ∑ i ∈ Finset.range r, d i ^ 2
  let C := (Fintype.card (Fin r → I):ℝ) * L * r * J
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨C,by unfold C; positivity,?_⟩
  intro g hg hkg T ht ht' hm hj
  let u := fun (i : ℕ) x => ‖components I g (r-(i+1)) (T x)‖
  have hi (i : ℕ) : Integrable (fun x => u i x ^ 2) μ :=
    square_integrable ((components_smooth hg _).continuous.comp T.continuous)
      ((component_compact hkg _).comp_homeomorph T)
  have htotal := total_nn μ (r-1) g
  have hcost (i : ℕ) : (∫ x, u i x ^ 2 ∂μ) ≤ J * (total μ (r-1) g)^2 := by
    let k := r-(i+1)
    have h0 := component_compact hkg k
    have hc := (components_smooth hg k).continuous
    have hq : Continuous (fun x => ‖components I g k x‖^2) := by fun_prop
    apply (HaefligerThurston.Factor.pullback_bound μ T (fderiv ℝ T.symm)
      (fun x => (ht'.differentiable (by simp) x).hasFDerivAt) hj hq
      (h0.comp_left (g := fun y => ‖y‖^2) (by simp)) (fun x => sq_nonneg _)).trans
    rw [← order_sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (order_nn ..)
      (order_le_total μ (show k ≤ r-1 by unfold k; omega) g) 2) hJ
  unfold C
  rw [mul_assoc (Fintype.card (Fin r → I) : ℝ),mul_assoc (Fintype.card (Fin r → I) : ℝ),
    mul_assoc (Fintype.card (Fin r → I) : ℝ)]
  apply array_sq _ (cut_integrable μ hs hg hkg ht r)
  intro t
  have hh (x : Space I) : ‖cutArray ψ g T r x t‖ ≤ ∑ i ∈ Finset.range r, d i * u i x := by
    apply cutoff_error_point hs hg hb (T x) (fun i => fderiv ℝ T x (axes t i))
    intro i
    exact ((fderiv ℝ T x).le_of_opNorm_le_of_le (hm x)
      (axes_norm t i).le).trans_eq (mul_one _)
  apply (lincomb_sq _ _ d u (fun _ => norm_nonneg _) (fun i _ => hi i) hh).trans
  have hsum : (∑ i ∈ Finset.range r, ∫ x, u i x ^ 2 ∂μ) ≤
      r * (J * (total μ (r-1) g)^2) := by
    apply (Finset.sum_le_sum (fun i _ => hcost i)).trans_eq
    simp
  exact (mul_le_mul_of_nonneg_left hsum hL).trans_eq (by ring)

end HaefligerThurston.Factor.Coordinates
