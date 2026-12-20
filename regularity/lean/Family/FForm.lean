import Family.FDet
import Family.FDir
import Family.CScalar

/-! Control of the leading logarithmic Jacobian derivative in one cell. -/

noncomputable section
namespace HTFamily.F
open Filter
open scoped Topology

private theorem form_eq_dir {d : ℕ} [NeZero d] {u : Scalar d} {θ : E d} {f : D d} {x : E d}
    (hu : ContDiff ℝ (d+1) u)
    (hf : (f : E d → E d) =ᶠ[𝓝 x] (fun y => y + u y • θ)) (l : Ind d) :
    form f x l =
      iteratedFDeriv ℝ d (fun y => Real.log |1 + dir u θ y|) x (fun j => basis (l j)) := by
  have heq : (fun y => Real.log |jac f y|) =ᶠ[𝓝 x]
      (fun y => Real.log |1 + dir u θ y|) := by
    filter_upwards [hf.eventuallyEq_nhds] with y hy
    rw [det_update u θ f y hu hy]
    rfl
  rw [form, (heq.iteratedFDeriv ℝ d).eq_of_nhds]

/-- A rank-one update has the prescribed leading logarithmic Jacobian derivative.
The threshold is uniform in the point, unit direction and coordinate tuple. -/
theorem form_approx (d : ℕ) [NeZero d] (K ε : ℝ) (hK : 0 < K) (he : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (u : Scalar d) (θ : E d) (f : D d) (x : E d), ‖θ‖ = 1 →
      ContDiff ℝ (d+1) u → (f : E d → E d) =ᶠ[𝓝 x] (fun y => y + u y • θ) →
      (∀ j : ℕ, j ≤ d → ‖iteratedFDeriv ℝ j u x‖ ≤ τ) →
      ‖iteratedFDeriv ℝ (d+1) u x‖ ≤ K →
      ∀ l : Ind d, |form f x l -
        iteratedFDeriv ℝ (d+1) u x (Fin.snoc (fun j => basis (l j)) θ)| ≤ ε := by
  obtain ⟨τ, hτ, hlog⟩ := scalar_log (d := d) K ε hK he
  refine ⟨τ, hτ, ?_⟩
  intro u θ f x hθ hu hf hlow htop l
  have h₁ : ∀ j : ℕ, j < d → ‖iteratedFDeriv ℝ j (dir u θ) x‖ ≤ τ :=
    fun j hj => (norm_iteratedFDeriv_dir_le hu hθ hj.le x).trans (hlow (j+1) hj)
  have h₂ := (norm_iteratedFDeriv_dir_le hu hθ (le_refl d) x).trans htop
  have h := hlog (dir u θ) x (dir_smooth hu θ) h₁ h₂
  let L := iteratedFDeriv ℝ d (fun y => Real.log |1 + dir u θ y|) x -
    iteratedFDeriv ℝ d (dir u θ) x
  rw [form_eq_dir hu hf l, ← iteratedFDeriv_dir hu θ (le_refl d)]
  have hL : ‖L (fun j => basis (l j))‖ ≤ ε := by
    apply (L.le_opNorm _).trans
    simpa [basis, EuclideanSpace.single] using (show ‖L‖ ≤ ε from h)
  rw [Real.norm_eq_abs] at hL
  exact hL

end HTFamily.F
