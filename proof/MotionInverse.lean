import MotionBounds

/-! First-derivative smallness controls inverses in every fixed order.
The displacement itself may be large. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}

open ThinArray.Slit.Analysis

lemma inverse_bound (h : Bounded u) (v : I → E → E)
    (g : ∀ i, ContDiff ℝ ∞ (v i))
    (e : ∀ i, v i = -(u i ∘ (v i+id)))
    (d : ∀ i x, ‖fderiv ℝ (u i) x‖ ≤ 1/2) :
    Bounded v := by
  refine ⟨g,?_⟩
  intro n
  induction n with
  | zero =>
    obtain ⟨a,b,c⟩ := h.value
    refine ⟨_,b,?_⟩
    intro i x j t
    rw [show j=0 by omega,norm_iteratedFDeriv_zero,e,Pi.neg_apply,norm_neg]
    exact c _ _
  | succ n ih =>
    obtain ⟨b,k,w⟩ := ih
    obtain ⟨c,t,f⟩ := h.estimate (n+1)
    have hk := count_nn (n+1)
    let a := 2 * (1 + count (n+1)*(b+1)^(n+1)) * c
    have z : 0 ≤ a := by unfold a;positivity
    refine ⟨b+a,add_nonneg k z,?_⟩
    intro i x j hj
    by_cases q : j=n+1
    · rw [q]
      exact (ThinArray.Slit.Analysis.next (h.smooth i) (g i) (e i) (d i)
        (f i) (w i x)).trans (le_add_of_nonneg_left k)
    exact (w i x j (by omega)).trans (le_add_of_nonneg_right z)

lemma inverse_family [CompleteSpace E] (h : Bounded u)
    (d : ∀ i x, ‖fderiv ℝ (u i) x‖ ≤ 1/2) :
    ∃ p : I → Equiv.Perm E, (∀ i x, p i x = x + u i x) ∧
      Bounded (fun i => ⇑(p i).symm - id) := by
  choose p h₁ h₂ e using fun i => ThinArray.Slit.Analysis.single (h.smooth i) (d i)
  refine ⟨p,e,inverse_bound h _ (fun i => (h₂ i).sub contDiff_id) ?_ d⟩
  intro i
  funext x
  have g := e i ((p i).symm x)
  rw [Equiv.apply_symm_apply] at g
  rw [Pi.neg_apply,Function.comp_apply,Pi.add_apply,Pi.sub_apply,id_eq,sub_add_cancel]
  exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub,←g,sub_self])

end HaefligerThurston.Motion
