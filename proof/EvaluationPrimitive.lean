import EvaluationGlobal
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.ContinuousMap.Compact
/-!
# The Volterra operator on continuous paths
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Path
open Set Metric Filter intervalIntegral
open scoped Topology ContDiff NNReal

abbrev Interval := Icc (0:ℝ) 1
abbrev Paths (E : Type) [TopologicalSpace E] := C(Interval,E)
def endpoint : Interval := ⟨1,zero_le_one,le_rfl⟩
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def extend (g : Paths E) (s : ℝ) := g (projIcc 0 1 zero_le_one s)

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma extend_cont (g : Paths E) : Continuous (extend g) :=
  g.continuous.comp continuous_projIcc

def primitive (g : Paths E) : Paths E :=
  ⟨fun s => ∫ v in (0:ℝ)..s.val, extend g v,
    (differentiable_integral_of_continuous (extend_cont g)).continuous.comp continuous_subtype_val⟩

def primitiveLinear (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    Paths E →ₗ[ℝ] Paths E where
  toFun := primitive
  map_add' g h := by
    apply ContinuousMap.ext; intro s
    exact integral_add ((extend_cont g).intervalIntegrable _ _) ((extend_cont h).intervalIntegrable _ _)
  map_smul' c g := by
    apply ContinuousMap.ext;intro s
    exact integral_smul c (extend g)

def volterra (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    Paths E →L[ℝ] Paths E :=
  (primitiveLinear E).mkContinuous 1 (by
    intro g
    rw [one_mul,ContinuousMap.norm_le _ (norm_nonneg g)]
    intro s
    have h : ‖∫ v in (0:ℝ)..s.val, extend g v‖ ≤ ‖g‖ * |s.val-0| :=
      norm_integral_le_of_norm_le_const (fun _ _ => g.norm_coe_le_norm _)
    rw [sub_zero,abs_of_nonneg s.property.1] at h
    exact h.trans (mul_le_of_le_one_right (norm_nonneg _) s.property.2))

def constant (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : E →L[ℝ] Paths E :=
  let T : E →ₗ[ℝ] Paths E := {
    toFun := ContinuousMap.const _
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  T.mkContinuous 1 (by
    intro x;rw [one_mul,ContinuousMap.norm_le _ (norm_nonneg x)]
    exact fun _ => le_rfl)

end HaefligerThurston.Evaluation.Path
