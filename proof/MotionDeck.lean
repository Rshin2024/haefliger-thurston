import MotionDrift

/-! On one old connected component the deck correction is one
bounded transverse translation. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}


lemma constant_bound {u : I → E} (e : 0≤b) (h : ∀ i, ‖u i‖≤b) :
    Bounded (fun i (_:E) => u i) := by
  refine ⟨fun _ => contDiff_const,fun n => ⟨b,e,?_⟩⟩
  intro i x k _
  by_cases t : k=0
  · rw [t,norm_iteratedFDeriv_zero]
    exact h i
  rw [iteratedFDeriv_const_of_ne t,Pi.zero_apply,norm_zero]
  exact e

lemma rapid_zero (a : Weight I) : LocalRapid a.val (fun _ : I => fun _ : E => (0:ℝ)) := by
  refine ⟨fun _ => contDiff_const,fun _ _ n => ⟨_,zero_rate _,?_⟩⟩
  intro i x _ k _
  by_cases t : k=0
  · rw [t,norm_iteratedFDeriv_zero,norm_zero]
    exact le_rfl
  rw [iteratedFDeriv_const_of_ne t,Pi.zero_apply,norm_zero]
  exact le_rfl

open Placement.Linear

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {q : Charts I E F}

theorem transverse_translation {u : I → E}
    (e : ∀ i, q.normal i (u i)=0) (c : 0≤b) (h : ∀ i, ‖u i‖≤b)
    (a : Weight I) (low : ∀ b : Weight I, Lower b ℝ F (n+1)) :
    ∃ φ : I → Spatial (ℝ × F), Stable a (n+1) φ ∧
      ∀ i z, (φ i).perm (q.frame i z) = q.frame i (z + u i) := by
  apply q.stable (u:=fun i (_:E) => u i) _ _ (constant_bound c h) _ low
  · intro i x t
    rfl
  · have y : (fun i => q.normal i ∘ (fun _ : E => u i)) = fun _ _ => (0:ℝ) :=
      funext fun i => funext fun _ => e i
    rw [y]
    exact rapid_zero a
  · intro i x
    rw [fderiv_const_apply,norm_zero]
    norm_num

end HaefligerThurston.Motion
