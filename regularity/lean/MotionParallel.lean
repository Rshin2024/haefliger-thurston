import MotionTransverse

/-! A small perturbation commuting with translations and having
rapid longitudinal drift acts trivially on projected strip homology. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}

namespace Charts
variable (q : Charts I E F) {i : I} {g : Equiv.Perm E}

def offset (q : Charts I E F) (u : I → E → E) (i : I) :=
  q.normal i ∘ u i ∘ q.enter i

def parallel (q : Charts I E F) (u : I → E → E) :=
  ∀ i x t, u i (x + q.axis i t) = u i x

lemma close (q : Charts I E F) (i : I) (p : ℝ × F) :
    (q.frame i).symm p = q.enter i p.2 + q.axis i p.1 := by
  have h := q.split i ((q.frame i).symm p)
  have t := (q.frame i).apply_symm_apply p
  change q.enter i ((q.frame i) _).2 + q.axis i ((q.frame i) _).1 = _ at h
  rw [t] at h;exact h.symm

lemma act (q : Charts I E F) (e : q.parallel u) (h : q.commutes i g)
    (w : ∀ x, g x=x + u i x) (p : ℝ × F) :
    q.frame i (g ((q.frame i).symm p)) =
      (p.1 + q.offset u i p.2,quotient h p.2) := by
  apply Prod.ext
  · rw [w,map_add,ContinuousLinearEquiv.apply_symm_apply,Prod.fst_add,q.close i p,e]
    rfl
  · rw [q.close i p,h,map_add,axis,ContinuousLinearEquiv.apply_symm_apply,Prod.snd_add,add_zero]
    rfl

variable [CompleteSpace E]
theorem realization (q : Charts I E F) (e : q.parallel u) (a : Weight I) (v : Bounded u)
    (d : ∀ i x, ‖fderiv ℝ (u i) x‖≤1/8) :
    ∃ f : I → ℝ → Equiv.Perm F, Passive a f ∧ ∀ i p,
      q.frame i ((q.frame i).symm p + u i ((q.frame i).symm p)) =
        (p.1+q.offset u i p.2,f i 1 p.2) := by
  obtain ⟨w,t,h⟩ := path a v d
  have hc (i s) : q.commutes i (w i s) := by
    intro x r
    rw [h,h,e,add_right_comm]
  refine ⟨_,q.transverse t hc,?_⟩
  intro i p
  have r (x) : w i 1 x = x+u i x := by rw [h,smoothTransition.one_of_one_le le_rfl,one_smul]
  exact (congrArg (q.frame i) (r _).symm).trans (q.act e (hc i 1) r p)

end Charts
end HaefligerThurston.Motion
