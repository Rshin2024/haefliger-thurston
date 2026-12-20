import MotionActor

/-! The longitudinal scalar of an actor in any admissible axis
chart, with a uniform inverse bound. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}

open Smooth Fourier Fourier.Slot
open Module
variable {ι : Type} [Fintype ι]


variable {o : ι} {q : Charts I (Space ι) F}

variable {q' : Charts I (Space ι) F} {e : Space ι ≃L[ℝ] ℝ × F}
    {L : I → Space ι ≃L[ℝ] Space ι}

namespace Arrow
open Fourier.Vertical
variable {X Y : Stage ι I} {r p : ℕ} (u : Actor a X Y r)

variable {u} {U : I → Axis ι}

structure Along (q : Charts I (Space ι) F) (X : Stage ι I) : Prop where
  used : ∀ i, q.axis i 1∈X.axes i
  unit : ∀ i, ‖q.axis i 1‖=1
  read : ∀ i z, q.normal i z = ⟪q.axis i 1,z⟫

lemma along_axis (q : Charts I (Space ι) F) (s : Aligned q U)
    (h : ∀ i, (U i).vector∈X.axes i) : Along q X := by
  refine ⟨?_,?_,s.normal⟩
  · intro i
    rcases s.axis i with a|a
    · rw [a];exact h _
    · rw [a];exact (X.axes i).neg_mem (h i)
  · intro i
    rcases s.axis i with a|a
    · rw [a];exact (U _).unit
    · rw [a,norm_neg];exact (U _).unit

lemma invariant (u : Actor a X Y r) (h : Along q X) : q.parallel (shift u) := by
  intro i x t
  have m : q.axis i t ∈ X.axes i := by
    rw [q.axis_linear]
    exact (X.axes i).smul_mem _ (h.used i)
  rw [shift,Function.comp_apply,offsetAt,u.passive i _ x _ m,map_add,
    add_sub_add_right_eq_sub]
  rfl

lemma scalar (u : Actor a X Y r) (h : Along q X) {b : ℝ} (i : I)
    (w : ‖(u.L i).symm.toContinuousLinearMap‖ ≤ b) :
    ∃ s : ℝ, 0≤s ∧ s≤b ∧ q.normal i ∘ shift u i =
      s • (fun z => ⟪q.axis i 1,offsetAt u.L u.g i z⟫) := by
  obtain ⟨d,t,k⟩ := u.scalar i
  obtain ⟨p,y⟩ := k _ (h.used i)
  have g := (u.L i).symm.toContinuousLinearMap.le_of_opNorm_le w (u.L i (q.axis i 1))
  change ‖(u.L i).symm (u.L i (q.axis i 1))‖ ≤ b * ‖u.L i (q.axis i 1)‖ at g
  rw [ContinuousLinearEquiv.symm_apply_apply,h.unit,p,norm_smul,h.unit,mul_one,
    Real.norm_of_nonneg t.le] at g
  refine ⟨d⁻¹,(inv_pos.mpr t).le,(inv_le_iff_one_le_mul₀ t).mpr ?_,?_⟩
  · exact g
  funext z
  rw [Function.comp_apply,h.read,Pi.smul_apply,smul_eq_mul]
  have v := y (shift u i z)
  rw [shift,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply] at v
  rw [v,inv_mul_cancel_left₀ t.ne']
  rfl

end Arrow
end HaefligerThurston.Motion
