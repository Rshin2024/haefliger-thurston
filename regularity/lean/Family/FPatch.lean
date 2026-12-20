import Family.FData
import Family.FPerm
import Family.FForm
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Local scalar models for vector displacements, including points at seams. -/
noncomputable section
namespace HTFamily.F
open Metric Filter FiniteOrderTools.Rapid
open scoped Topology ContDiff
variable {d : ℕ}

def Patch (w : E d → E d) (v : E d → Tensor d) (K τ ε : ℝ) (x : E d) : Prop :=
  ∃ (u : Scalar d) (θ : E d), ‖θ‖ = 1 ∧ ContDiff ℝ (d+1) u ∧
    w =ᶠ[𝓝 x] (fun y => u y • θ) ∧ Size u (d+1) K ∧ Size u d τ ∧
    ∀ l : Ind d,
      |iteratedFDeriv ℝ (d+1) u x (Fin.snoc (fun j => basis (l j)) θ) - v x l| ≤ ε

variable {w : E d → E d} {v : E d → Tensor d} {K τ ε : ℝ} {x : E d}

theorem Patch.zero [NeZero d] (hw : w =ᶠ[𝓝 x] fun _ => 0) (hv : ∀ l, v x l = 0)
    (hK : 0 ≤ K) (ht : 0 ≤ τ) (he : 0 ≤ ε) : Patch w v K τ ε x := by
  have bound (m : ℕ) (a : ℝ) (ha : 0 ≤ a) : Size (fun _ : E d => (0:ℝ)) m a := by
    intro y j _
    simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero] using ha
  refine ⟨fun _ => 0, basis 0, by simp [basis], contDiff_const, ?_,
    bound _ _ hK, bound _ _ ht, ?_⟩
  · simpa only [zero_smul] using hw
  · intro l
    simpa [hv l] using he

theorem Patch.regular (h : Patch w v K τ ε x) : ContDiffAt ℝ (d+1) w x := by
  obtain ⟨u,θ,_,hu,he,_⟩ := h
  have hc : ContDiff ℝ (d+1) (fun y => u y • θ) := hu.smul contDiff_const
  exact hc.contDiffAt.congr_of_eventuallyEq he

theorem Patch.bound [NeZero d] (h : Patch w v K τ ε x) : At w (d+1) x K := by
  obtain ⟨u,θ,hθ,hu,he,hs,_⟩ := h
  intro j hj
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  exact smul_size u θ K hu hθ hs x j hj

/-- One threshold works for every cell, direction and output component. -/
theorem patch_approx (d : ℕ) [NeZero d] (K ε : ℝ) (hK : 0 < K) (he : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (w : E d → E d) (v : E d → Tensor d) (f : D d) (x : E d),
      (∀ y, f y = y + w y) → Patch w v K τ (ε/2) x → ‖form f x - v x‖ ≤ ε := by
  obtain ⟨τ, ht, H⟩ := form_approx d K (ε/2) hK (half_pos he)
  refine ⟨τ, ht, ?_⟩
  rintro w v f x hf ⟨u, θ, hθ, hu, hloc, hs, hb, herr⟩
  have hform : (f : E d → E d) =ᶠ[𝓝 x] fun y => y + u y • θ := by
    filter_upwards [hloc] with y hy
    rw [hf y, hy]
  have hclose := H u θ f x hθ hu hform (hb x) (hs x (d+1) le_rfl)
  refine (pi_norm_le_iff_of_nonneg he.le).mpr ?_
  intro l
  rw [Pi.sub_apply, Real.norm_eq_abs]
  generalize hm : iteratedFDeriv ℝ (d+1) u x (Fin.snoc (fun j => basis (l j)) θ) = m at *
  have h₁ := abs_le.mp (hclose l)
  have h₂ := abs_le.mp (herr l)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end HTFamily.F

