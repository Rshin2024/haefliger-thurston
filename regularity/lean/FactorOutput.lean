import FactorMotion
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Acting on the output index of a derivative tensor
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry
open scoped ContDiff
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] (I : Type*) [Fintype I]

abbrev Blocks (I X : Type*) := PiLp 2 (fun _ : I => X)

def onBlocks (A : X →L[ℝ] X) : Blocks I X →L[ℝ] Blocks I X :=
  LinearMap.toContinuousLinearMap {
    toFun v := WithLp.toLp 2 (fun i => A (v i))
    map_add' v w := by
      apply PiLp.ext
      intro i
      exact map_add A (v i) (w i)
    map_smul' c v := by
      apply PiLp.ext
      intro i
      exact map_smul A c (v i)
  }

lemma onBlocks_apply (A : X →L[ℝ] X) (v : Blocks I X) (i : I) :
    onBlocks I A v i = A (v i) := rfl

lemma onBlocks_le (A : X →L[ℝ] X) : ‖onBlocks I A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [onBlocks_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

lemma onBlocks_lower (A : X →L[ℝ] X) (ha : ∀ v, ‖v‖ ≤ 2*‖A v‖) (v : Blocks I X) :
    ‖v‖ ≤ 2 * ‖onBlocks I A v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [onBlocks_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (ha _) 2

namespace Data
variable {a : Atlas X} {δ η ε : ℝ} {g : X → X} (b : Data a δ η ε g)

def Qtop (i : Fin a.m) (x : X) :=
  onBlocks I (fderiv ℝ (b.Q i.castSucc) (b.T i x))

def Ftop (i : Fin a.m) (x : X) :=
  onBlocks I (fderiv ℝ (a.ρ i • g) (b.T i x))

lemma Qtop_lower (i : Fin a.m) (x : X) (v : Blocks I X) :
    ‖v‖ ≤ 2*‖b.Qtop I i x v‖ := onBlocks_lower I _ (b.top_Q i.castSucc (b.T i x)) v

lemma Ftop_upper (i : Fin a.m) (x : X) :
    ‖b.Ftop I i x‖ ≤ 2*ε := (onBlocks_le ..).trans (b.top_cutoff i _)

end Data
end HaefligerThurston.Factor.Geometry
