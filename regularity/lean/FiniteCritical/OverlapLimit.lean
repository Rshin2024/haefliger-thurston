import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Uniform limits of the finite-order jets of a net, allowing arbitrary
finite subsets of a possibly infinite Whitney family as the indices. -/

noncomputable section
namespace Critical.Overlap
open Filter Metric
open scoped Topology ContDiff

variable {X Y ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l : Filter ι} [l.NeBot] {r : ℕ} {f : ι → X → Y} {u : X → Y}

theorem jet_limit (V : ∀ j : ℕ, X → X [×j]→L[ℝ] Y)
    (h0 : iteratedFDeriv ℝ 0 u = V 0)
    (hf : ∀ i, ContDiff ℝ r (f i))
    (h : ∀ j ≤ r, TendstoUniformly (fun i => iteratedFDeriv ℝ j (f i)) (V j) l) :
    ContDiff ℝ r u ∧ ∀ j ≤ r, iteratedFDeriv ℝ j u = V j := by
  have der (j : ℕ) (hj : j < r) (x : X) :
      HasFDerivAt (V j)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => X) Y (V (j+1) x)) x := by
    let c := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => X) Y
    have hc : TendstoUniformly (fun i => fderiv ℝ (iteratedFDeriv ℝ j (f i)))
        (c ∘ V (j+1)) l := by
      have cv := c.isometry.uniformContinuous.comp_tendstoUniformly (h (j+1) hj)
      have eq : (fun i => c ∘ iteratedFDeriv ℝ (j+1) (f i)) =
          (fun i => fderiv ℝ (iteratedFDeriv ℝ j (f i))) := by
        funext i z
        rw [Function.comp_apply, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
        exact c.apply_symm_apply _
      rw [eq] at cv
      exact cv
    apply hasFDerivAt_of_tendstoUniformly hc _ ((h j hj.le).tendsto_at) x
    intro i z
    exact ((hf i).differentiable_iteratedFDeriv (by exact_mod_cast hj) z).hasFDerivAt
  have actual (j : ℕ) (hj : j ≤ r) : iteratedFDeriv ℝ j u = V j := by
    induction j with
    | zero => exact h0
    | succ j ih =>
      rw [iteratedFDeriv_succ_eq_comp_left, ih (Nat.le_of_succ_le hj)]
      funext x
      rw [Function.comp_apply, (der j hj x).fderiv, LinearIsometryEquiv.symm_apply_apply]
  refine ⟨?_, actual⟩
  rw [show (r : ℕ∞ω) = ((r : ℕ∞) : ℕ∞ω) by simp, contDiff_iff_continuous_differentiable]
  constructor
  · intro j hj
    have hle : j ≤ r := by exact_mod_cast hj
    rw [actual j hle]
    exact (h j hle).continuous (Eventually.frequently (Eventually.of_forall
      (fun i => (hf i).continuous_iteratedFDeriv (by exact_mod_cast hle))))
  · intro j hj
    have hlt : j < r := by exact_mod_cast hj
    rw [actual j hlt.le]
    exact fun x => (der j hlt x).differentiableAt

end Critical.Overlap

