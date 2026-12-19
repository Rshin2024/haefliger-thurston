import CellsBasic
import GermDisk

/-! Passing from the maximum-norm CW cell to the Euclidean filling problem. -/
noncomputable section
namespace HaefligerThurston.Cells
open scoped Topology

namespace NormChange

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Keep the radius in the source norm and the direction in the target space. -/
def rescale (e : E ≃L[ℝ] F) (x : E) : F := (‖x‖ / ‖e x‖) • e x

lemma norm_rescale (e : E ≃L[ℝ] F) (x : E) : ‖rescale e x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, rescale]
  have he : e x ≠ 0 := fun h => hx (e.injective (h.trans (map_zero e).symm))
  rw [rescale, norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he)]

lemma inverse (e : E ≃L[ℝ] F) (x : E) : rescale e.symm (rescale e x) = x := by
  by_cases hx : x = 0
  · simp [hx, rescale]
  have he : e x ≠ 0 := fun h => hx (e.injective (h.trans (map_zero e).symm))
  have hc := div_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr he)
  rw [rescale, norm_rescale, rescale, map_smul, e.symm_apply_apply, norm_smul,
    Real.norm_of_nonneg hc.le, smul_smul, div_mul_eq_mul_div, mul_comm ‖x‖,
    div_self (mul_pos hc (norm_pos_iff.mpr hx)).ne', one_smul]

lemma continuous_rescale (e : E ≃L[ℝ] F) : Continuous (rescale e) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    change Filter.Tendsto (rescale e) (𝓝 0) (𝓝 (rescale e 0))
    rw [show rescale e 0 = 0 by simp [rescale], tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_rescale]
    simpa using (continuous_norm.tendsto (0 : E))
  have he : e x ≠ 0 := fun h => hx (e.injective (h.trans (map_zero e).symm))
  exact (continuousAt_id.norm.div e.continuous.continuousAt.norm
    (norm_ne_zero_iff.mpr he)).smul e.continuous.continuousAt

def radial (e : E ≃L[ℝ] F) : E ≃ₜ F where
  toFun := rescale e
  invFun := rescale e.symm
  left_inv := inverse e
  right_inv := inverse e.symm
  continuous_toFun := continuous_rescale e
  continuous_invFun := continuous_rescale e.symm

end NormChange

private def coords (k : ℕ) : (Fin (k+1) → ℝ) ≃L[ℝ] Geometric.Model (k+1) :=
  (EuclideanSpace.equiv (Fin (k+1)) ℝ).symm

/-- Radial identification of the closed CW cell with the round disk. -/
def round (k : ℕ) : Cell (k+1) ≃ₜ Extension.Ball k :=
  (NormChange.radial (coords k)).subtype (by
    intro x
    change x ∈ Metric.closedBall (0 : Fin (k+1) → ℝ) 1 ↔
      NormChange.rescale (coords k) x ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall, dist_zero_right, Metric.mem_closedBall, dist_zero_right,
      NormChange.norm_rescale])

/-- Restriction of the same radial identification to the attaching sphere. -/
def rim (k : ℕ) : Skin (k+1) ≃ₜ Extension.Sphere k :=
  (NormChange.radial (coords k)).subtype (by
    intro x
    change x ∈ Metric.sphere (0 : Fin (k+1) → ℝ) 1 ↔
      NormChange.rescale (coords k) x ∈ Metric.sphere 0 1
    rw [Metric.mem_sphere, dist_zero_right, Metric.mem_sphere, dist_zero_right,
      NormChange.norm_rescale])

lemma round_inc (k : ℕ) (t : Skin (k+1)) :
    round k (inc (k+1) t) = Geometric.sphereInclusion k (rim k t) := rfl

lemma fill_sphere {Y : Type} [TopologicalSpace Y] {y : Y} {k : ℕ} (hk : 0 < k)
    (h₀ : Subsingleton (π_ 0 Y y)) (hₖ : Subsingleton (π_ k Y y))
    (f : C(Skin (k+1),Y)) :
    ∃ g : C(Cell (k+1),Y), ∀ z, g (inc (k+1) z) = f z := by
  let a := f.comp ⟨(rim k).symm, (rim k).symm.continuous⟩
  obtain ⟨g,hg⟩ := Extension.extend_sphere hk h₀ hₖ a
  refine ⟨g.comp ⟨round k,(round k).continuous⟩, fun z => ?_⟩
  change g (round k (inc (k+1) z)) = _
  rw [round_inc, hg]
  exact congrArg f ((rim k).symm_apply_apply z)

end HaefligerThurston.Cells
