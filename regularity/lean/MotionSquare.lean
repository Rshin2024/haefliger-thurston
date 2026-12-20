import MotionFactor

/-! A square with different domain and range charts induces a
literal equality on the ordinary plot chains. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}

open Placement.Linear
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma square (l r : E ≃L[ℝ] F) (x : Spatial E) (y : Spatial F)
    (h : ∀ z, r (x.perm z) = y.perm (l z)) (u : Diff E) :
    linearChange r (x.action u) = y.action (linearChange l u) := by
  apply Subtype.ext
  apply Equiv.ext
  intro p
  have e : x.perm.symm (r.symm p) = l.symm (y.perm.symm p) := by
    apply l.injective
    apply y.perm.injective
    rw [←h,Equiv.apply_symm_apply,r.apply_symm_apply,l.apply_symm_apply,
      Equiv.apply_symm_apply]
  change r (x.perm (Rapid.act u (x.perm.symm (r.symm p)))) =
    y.perm (l (Rapid.act u (l.symm (y.perm.symm p))))
  rw [e,h]

lemma chain_square (l r : E ≃L[ℝ] F) (x : Spatial E) (y : Spatial F)
    (h : ∀ z, r (x.perm z) = y.perm (l z)) (v : (ordinary E).A) :
    (linearMap r).linear (x.ordinaryMap.linear v) =
      y.ordinaryMap.linear ((linearMap l).linear v) := by
  apply Model.on_gen (f:=(linearMap r).linear.comp x.ordinaryMap.linear)
    (g:=y.ordinaryMap.linear.comp (linearMap l).linear)
  intro n q
  simp only [AddMonoidHom.comp_apply,Model.Map.linear_gen]
  exact congrArg (Model.gen (M:=ordinary F)) (AffinePlot.Plot.ext fun _ => square l r x y h _)

lemma linear_square (l r : E ≃L[ℝ] F) (x : Spatial E) (y : Spatial F)
    (L : F ≃L[ℝ] F) (h : ∀ z, r (x.perm z) = L (y.perm (l z))) (v : (ordinary E).A) :
    (linearMap r).linear (x.ordinaryMap.linear v) =
      (linearMap L).linear (y.ordinaryMap.linear ((linearMap l).linear v)) := by
  rw [chain_square l r x ((Comparison.fromLinear L).after y) h,
    Spatial.after_linear,Comparison.linear_action]

end HaefligerThurston.Motion
