import MotionSmall

/-! Slicing a time-preserving permutation of the product.
The same operation slices the inverse. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}

variable {q : Equiv.Perm (ℝ × E)}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma fixed_back (e : ∀ x, (q x).1=x.1) (x : ℝ × E) : (q.symm x).1=x.1 := by
  have h := e (q.symm x)
  rw [Equiv.apply_symm_apply] at h;exact h.symm

def fiber (q : Equiv.Perm (ℝ × E)) (e : ∀ x, (q x).1=x.1) (t : ℝ) : Equiv.Perm E where
  toFun x := (q (t,x)).2
  invFun x := (q.symm (t,x)).2
  left_inv x := by
    change (q.symm (t,(q (t,x)).2)).2=x
    rw [show (t,(q (t,x)).2)=q (t,x) from Prod.ext (e (t,x)).symm rfl,
      Equiv.symm_apply_apply]
  right_inv x := by
    change (q (t,(q.symm (t,x)).2)).2=x
    rw [show (t,(q.symm (t,x)).2)=q.symm (t,x) from Prod.ext (fixed_back e (t,x)).symm rfl,
      Equiv.apply_symm_apply]

def rescale (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (b : ℝ) :=
  (b • ContinuousLinearMap.fst ℝ ℝ E).prod (proj E)

lemma slice_jets {w : I → ℝ × E → ℝ × E} (e : Bounded (fun i => w i - id))
    (a : Weight I) (U : I → Set (ℝ × E)) (b : ℝ) :
    Jets a.val U (fun i z => (w i (b*z.1,z.2)).2) := by
  have h : Jets a.val (fun _ => univ) w := by
    have p := (e.jets a (fun _ => univ)).add (Jets.identity a.val _) (fun i => (a.positive i).le)
    simpa only [sub_add_cancel] using p
  have r := h.comp (Jets.linear a.val U (rescale E b)) (fun i => (a.positive i).le)
    (fun _ _ _ => mem_univ _)
  exact r.post (fun _ => proj E) (Moderate.const _ (norm_nonneg _))

end HaefligerThurston.Motion
