import MotionFiber

/-! The passive isotopy criterion for uniformly bounded smooth
perturbations with derivative norm at most one eighth. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}


theorem path [CompleteSpace E] (a : Weight I) (v : Bounded u)
    (d : ∀ i x, ‖fderiv ℝ (u i) x‖≤1/8) :
    ∃ f : I → ℝ → Equiv.Perm E, Passive a f ∧ ∀ i t x, f i t x = x + smoothTransition t • u i x := by
  obtain ⟨b,h,r⟩ := slow_exists v d
  have s := slow_bound h v
  obtain ⟨w,e,l⟩ := inverse_family s r
  have t (i x) : w i x = (x.1,x.2 + smoothTransition (b⁻¹*x.1) • u i x.2) :=
    (e i x).trans (slow_apply _ _)
  have k (i x) : (w i x).1 = x.1 := by rw [t]
  have g : Bounded (fun i => ⇑(w i) - id) := by
    have f (i) : ⇑(w i) - id = slow b (u i) := by
      funext x
      rw [Pi.sub_apply,id_eq,e,add_sub_cancel_left]
    simp only [f]
    exact s
  let p (i) (r : ℝ) := fiber (w i) (k i) (b*r)
  have value (i) (r : ℝ) (x : E) :
      p i r x = x + smoothTransition r • u i x := by
    change (w i (b*r,x)).2 = _
    rw [t]
    dsimp only
    rw [inv_mul_cancel_left₀ (by positivity : b≠0)]
  refine ⟨p,⟨?_,?_,?_,?_⟩,value⟩
  · intro i
    apply Equiv.ext
    intro x
    rw [value,smoothTransition.zero_of_nonpos le_rfl,zero_smul,add_zero];rfl
  · intro R hR
    obtain ⟨C,q,u⟩ := v.value
    refine ⟨R+C,add_nonneg hR q,fun i t _ x hx => ?_⟩
    rw [value]
    refine (norm_add_le ..).trans (add_le_add hx ?_)
    rw [norm_smul,Real.norm_of_nonneg (smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one t)).trans (u _ _)
  · exact fun _ _ => slice_jets (w:=fun i => w i) g a _ b
  · exact fun _ _ => slice_jets (w:=fun i => (w i).symm) l a _ b

theorem perturb [CompleteSpace E] (a : Weight I) (v : Bounded u)
    (d : ∀ i x, ‖fderiv ℝ (u i) x‖≤1/8) :
    ∃ f : I → ℝ → Equiv.Perm E, Passive a f ∧ ∀ i x, f i 1 x = x + u i x := by
  obtain ⟨f,h,e⟩ := path a v d
  refine ⟨f,h,?_⟩
  intro i x
  rw [e,smoothTransition.one_of_one_le le_rfl,one_smul]

end HaefligerThurston.Motion
