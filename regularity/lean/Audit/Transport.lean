import Audit.Comparison

/-! Cubical classes and ordinary sphere extension on the two presentations. -/
noncomputable section
namespace RegularityProfile.Audit
open scoped Topology unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def asMap (e : X ≃ₜ Y) : C(X,Y) := ⟨e,e.continuous⟩

/-- Transport relative cubes and all their relative homotopies. -/
def onCubes (e : X ≃ₜ Y) (x : X) (i : ℕ) :
    π_ i X x ≃ π_ i Y (e x) := by
  let u : GenLoop (Fin i) X x ≃ GenLoop (Fin i) Y (e x) :=
    { toFun := fun f => ⟨(asMap e).comp f.val, fun y hy => congrArg e (f.property y hy)⟩
      invFun := fun g => ⟨(asMap e.symm).comp g.val, fun y hy =>
        (congrArg e.symm (g.property y hy)).trans (e.symm_apply_apply _)⟩
      left_inv := fun f => GenLoop.ext _ _ fun t => e.symm_apply_apply (f t)
      right_inv := fun g => GenLoop.ext _ _ fun t => e.apply_symm_apply (g t) }
  refine Quotient.congr u ?_
  intro f g
  change f.val.HomotopicRel g.val (Cube.boundary (Fin i)) ↔
    (u f).val.HomotopicRel (u g).val (Cube.boundary (Fin i))
  refine ⟨fun h => h.comp_continuousMap (asMap e), fun h => ?_⟩
  have hl (a : GenLoop (Fin i) X x) : (asMap e.symm).comp (u a).val = a.val :=
    ContinuousMap.ext fun t => e.symm_apply_apply (a t)
  simpa only [hl] using h.comp_continuousMap (asMap e.symm)

theorem pi_zero_iff (x : X) : Subsingleton (π_ 0 X x) ↔ PathConnectedSpace X := by
  rw [(HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := x)).subsingleton_congr,
    pathConnectedSpace_iff_zerothHomotopy]
  exact ⟨fun h => ⟨⟨ZerothHomotopy.mk x⟩,h⟩, fun h => h.2⟩

theorem bounds_transport {k : ℕ} (e : X ≃ₜ Y) (f : C(Sphere k,X)) :
    Bounds f ↔ Bounds ((asMap e).comp f) := by
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨(asMap e).comp g,fun z => congrArg e (hg z)⟩
  · rintro ⟨g,hg⟩
    exact ⟨(asMap e.symm).comp g,fun z =>
      (congrArg e.symm (hg z)).trans (e.symm_apply_apply _)⟩

variable [Regularity]

theorem through_strings (n : ℕ) (x : Framed n) :
    (∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Framed n) x)) ↔
    (∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (StringFiber n) (stringFiberHomeo n x))) := by
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  exact (onCubes (stringFiberHomeo n) x i).subsingleton_congr

theorem sphere_strings (n k : ℕ) :
    (∀ f : C(Sphere k,Framed n), Bounds f) ↔
      (∀ f : C(Sphere k,StringFiber n), Bounds f) := by
  constructor
  · exact fun h f => (bounds_transport (stringFiberHomeo n).symm f).mpr (h _)
  · exact fun h f => (bounds_transport (stringFiberHomeo n) f).mpr (h _)

end RegularityProfile.Audit
