import AffinePlotLattice

/-!
# Orientation of periodic lift maps

The Jacobian determinant never vanishes for a smooth permutation
with smooth inverse. If the map agrees with the identity on a nonempty
open set then the determinant is everywhere positive.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Sheets
open Rapid Set Metric Filter
open scoped Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → E}

def Positive (f : E → E) := ∀ x, 0 < (fderiv ℝ f x).det

lemma det_id (x : E) : (fderiv ℝ id x).det = 1 := by
  rw [fderiv_id]
  exact LinearMap.det_id

lemma det_product (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E) :
    (fderiv ℝ (f ∘ g) x).det = (fderiv ℝ f (g x)).det * (fderiv ℝ g x).det := by
  rw [fderiv_comp x (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)]
  exact LinearMap.det_comp (fderiv ℝ f (g x)).toLinearMap (fderiv ℝ g x).toLinearMap

lemma Positive.comp (a : Positive f) (b : Positive g)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : Positive (f ∘ g) := by
  intro x
  rw [det_product hf hg]
  exact mul_pos (a _) (b _)

lemma Positive.inv (a : Positive f) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (e : f ∘ g = id) : Positive g := by
  intro x
  have h := det_product hf hg x
  rw [e,det_id] at h
  apply pos_of_mul_pos_right _ (a (g x)).le
  rw [← h]
  exact zero_lt_one

lemma positive_near_id (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (e : g ∘ f = id)
    {x : E} (hx : f =ᶠ[𝓝 x] id) : Positive f := by
  let d : E → ℝ := fun y => (fderiv ℝ f y).det
  have hd : Continuous d :=
    ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv (by simp))
  have h₁ : d x = 1 := by
    unfold d
    rw [hx.fderiv_eq,det_id]
  intro y
  by_contra! h
  obtain ⟨z,hz⟩ := intermediate_value_univ y x hd (show (0:ℝ) ∈ Set.Icc (d y) (d x) from
    ⟨h,h₁.symm ▸ zero_le_one⟩)
  have H := det_product hg hf z
  change (fderiv ℝ f z).det = 0 at hz
  rw [e,det_id,hz,mul_zero] at H
  exact one_ne_zero H

variable {ι : Type} [Fintype ι] {u : Diff (Smooth.Space ι)}

lemma positive_repeat (hu : Fixes (supportBall ι) u)
    (e : repeatMap u⁻¹ ∘ repeatMap u = id) : Positive (repeatMap u) := by
  rcases subsingleton_or_nontrivial (Smooth.Space ι) with h | h
  · have eq : repeatMap u = id := funext fun _ => h.elim _ _
    rw [eq]
    intro x
    rw [det_id]
    exact zero_lt_one
  obtain ⟨x,hx⟩ := exists_norm_eq (Smooth.Space ι) (by norm_num : (0:ℝ) ≤ 1/4)
  apply positive_near_id (repeat_smooth hu) (repeat_smooth hu.inv) e (x:=x)
  have ha : x ∈ ball (0:Smooth.Space ι) (1/3) := mem_ball_zero_iff.mpr (by linarith)
  have hb : x ∈ (closedBall (0:Smooth.Space ι) (1/8))ᶜ := by
    rw [mem_compl_iff,mem_closedBall_zero_iff]
    linarith
  filter_upwards [isOpen_ball.mem_nhds ha,isClosed_closedBall.isOpen_compl.mem_nhds hb]
    with y h₁ h₂
  rw [repeat_zero u (mem_ball_zero_iff.mp h₁),hu _ (fun hy => h₂ (ball_subset_closedBall hy)),id_eq]

end HaefligerThurston.AffinePlot.Sheets
