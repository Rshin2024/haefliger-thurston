import Range.BIncl

/-! Support enlargement is injective on the marked quotient and its chains. -/
noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear FiniteTransport

theorem zIncl_injective (n r : ℕ) (M : Marks) {U V : Set (E n)} (h : U ⊆ V)
    (k : ℕ) : Function.Injective ((zIncl n r M h).f (n := k)) := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      intro he
      apply YObj.cls_eq.mpr
      change (a.incl h).Same (b.incl h)
      exact YObj.cls_eq.mp he

private theorem map_eq_of_f {A B : Model} {f g : Model.Map A B}
    (he : ∀ k (x : A.obj k), f.f x = g.f x) : f = g := by
  cases f with
  | mk f _ _ =>
    cases g with
    | mk g _ _ =>
      have eq : @f = @g := by
        funext k x
        exact he k x
      subst g
      rfl

theorem zIncl_comp (n r : ℕ) (M : Marks) {U V W : Set (E n)} (h : U ⊆ V) (g : V ⊆ W) :
    (zIncl n r M g).comp (zIncl n r M h) = zIncl n r M (h.trans g) := by
  apply map_eq_of_f
  intro k x
  induction x using Quotient.inductionOn with
  | _ _ => rfl

/-- A degreewise retraction of labels suffices for injectivity on the free chains.
The retraction is not required to preserve face maps. -/
theorem zIncl_linear_injective (n r : ℕ) (M : Marks) {U V : Set (E n)} (h : U ⊆ V) :
    Function.Injective (zIncl n r M h).linear := by
  let (k : ℕ) : Nonempty ((Z n r M U).obj k) := ⟨(Z n r M U).base k⟩
  let back : (Z n r M V).A →+ (Z n r M U).A :=
    Model.extend fun k x => Model.gen (M := Z n r M U)
      (Function.invFun ((zIncl n r M h).f (n := k)) x)
  have hel : Function.LeftInverse back (zIncl n r M h).linear := by
    intro x
    apply Model.on_gen (f := back.comp (zIncl n r M h).linear) (g := AddMonoidHom.id _)
    intro k a
    rw [AddMonoidHom.comp_apply, Model.Map.linear_gen]
    unfold back
    rw [Model.extend_gen, Function.leftInverse_invFun (zIncl_injective n r M h k) a]
    rfl
  exact hel.injective

end HTRange
