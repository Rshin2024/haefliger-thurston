import ThinCompareAll

/-!
# Exact slotwise naturality of contraction and padding
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Comparison
open Rapid Filter Real Set Metric AffinePlot Placement.Linear

variable {I E F P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a b : Weight I} {n p : ℕ}

lemma spatial_square (e : E ≃L[ℝ] F) (u : Spatial E) (v : Spatial F)
    (he : ∀ x, e (u.perm x) = v.perm (e x)) (x : Diff E) :
    linearChange e (u.action x) = v.action (linearChange e x) := by
  apply Subtype.ext
  apply Equiv.ext
  intro y
  have hv : u.perm.symm (e.symm y) = e.symm (v.perm.symm y) := by
    apply e.injective
    apply v.perm.injective
    rw [← he,Equiv.apply_symm_apply,e.apply_symm_apply,e.apply_symm_apply,
      Equiv.apply_symm_apply]
  change e (u.perm (Rapid.act x (u.perm.symm (e.symm y)))) =
    v.perm (e (Rapid.act x (e.symm (v.perm.symm y))))
  rw [hv,he]

lemma map_square (e : E ≃L[ℝ] F) (u : Spatial E) (v : Spatial F)
    (he : ∀ x, e (u.perm x) = v.perm (e x)) (z : (ordinary E).A) :
    (linearMap e).linear (u.ordinaryMap.linear z) =
      v.ordinaryMap.linear ((linearMap e).linear z) := by
  apply Model.on_gen (f:=(linearMap e).linear.comp u.ordinaryMap.linear)
    (g:=v.ordinaryMap.linear.comp (linearMap e).linear)
  intro n x
  simp only [AddMonoidHom.comp_apply,Model.Map.linear_gen]
  exact congrArg (Model.gen (M:=ordinary F)) (Plot.ext fun _ => spatial_square e u v he _)

def fromLinear (e : E ≃L[ℝ] E) : Spatial E :=
  ⟨e.toEquiv,e.contDiff,e.symm.contDiff⟩

lemma linear_action (e : E ≃L[ℝ] E) (z : (ordinary E).A) :
    (fromLinear e).ordinaryMap.linear z = (linearMap e).linear z := by
  apply Model.on_gen
  intro n x
  rw [Model.Map.linear_gen,Model.Map.linear_gen]
  exact congrArg (Model.gen (M:=ordinary E)) (Plot.ext fun _ => Subtype.ext
    (Equiv.ext fun _ => rfl))

omit [FiniteDimensional ℝ P] in
lemma homogeneous (M : (ℝ × P) ≃L[ℝ] (ℝ × P)) (b : Weight I) (i : I) (x : ℝ × P) :
    M (((Length.full b).frame P i).perm x) = ((Length.full b).frame P i).perm (M x) := by
  rw [Length.frame_apply,Length.frame_apply,map_smul]

lemma padded (M : I → (ℝ × P) ≃L[ℝ] (ℝ × P)) (b : Weight I) (i : I)
    (z : (ordinary (ℝ × P)).A) :
    (pad b P i).linear ((linearMap (M i)).linear z) =
      (linearFrame M Trivial i).ordinaryMap.linear ((pad b P i).linear z) := by
  let L := (remove (ℝ × P)).symm
  have e (x : ℝ × P) : L ((fromLinear (M i)).perm x) = (linearFrame M Trivial i).perm (L x) := rfl
  rw [pad,Model.Map.comp_linear,Model.Map.comp_linear,
    ← map_square (M i) _ _ (homogeneous (M i) b i),← linear_action, map_square L _ _ e]

lemma into_commutes (M : I → (ℝ × P) ≃L[ℝ] (ℝ × P))
    (e : Assembly.Rates.Dominates b.val a.val) {x y : Values I (ℝ × P)}
    (h : ∀ i, y i = (linearMap (M i)).linear (x i)) (i : I) :
    (into e P).f y i = (linearFrame M Trivial i).ordinaryMap.linear ((into e P).f x i) := by
  change (pad b P i).linear (y i) = (linearFrame M Trivial i).ordinaryMap.linear
    ((pad b P i).linear (x i))
  rw [h,padded]

end HaefligerThurston.ThinArray.Internal.Comparison
