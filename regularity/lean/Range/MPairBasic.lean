import Range.MVariant

/-! The columns with no variants and one variant as based vertical models. -/
noncomputable section
namespace HTRange
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {n r k : ℕ} {M : Marks} {U : Set (E n)}

/-- Extend a left inverse on labels to the ambient integral groups. -/
theorem pair_linear_inverse {A B : Model} (f : Model.Map A B) (g : Model.Map B A)
    (h : ∀ j (x : A.obj j), g.f (f.f x) = x) (z : A.A) :
    g.linear (f.linear z) = z := by
  apply Model.on_gen (f := g.linear.comp f.linear) (g := AddMonoidHom.id _)
  intro j x
  rw [AddMonoidHom.comp_apply, Model.Map.linear_gen, Model.Map.linear_gen, h]
  rfl

def readZero (n r : ℕ) (M : Marks) (U : Set (E n)) :
    Model.Map (N n r M U 0) (Z n r M U) where
  f x := NObj.tip x
  based _ := rfl
  pull _ _ := rfl

def writeZero (n r : ℕ) (M : Marks) (U : Set (E n)) :
    Model.Map (Z n r M U) (N n r M U 0) where
  f z := ⟨z, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  based _ := NObj.ext rfl (fun i => Fin.elim0 i)
  pull _ _ := NObj.ext rfl (fun i => Fin.elim0 i)

def readOne (n r : ℕ) (M : Marks) (U : Set (E n)) :
    Model.Map (N n r M U 1) (Y n r M U) where
  f x := NObj.row x 0
  based _ := rfl
  pull _ _ := rfl

def writeOne (n r : ℕ) (M : Marks) (U : Set (E n)) :
    Model.Map (Y n r M U) (N n r M U 1) where
  f y := ⟨YObj.cls y, fun _ => y, fun _ => rfl⟩
  based _ := rfl
  pull _ _ := rfl

theorem writeZero_readZero_obj (x : NObj n r M U 0 k) :
    (writeZero n r M U).f ((readZero n r M U).f x) = x :=
  NObj.ext rfl (fun i => Fin.elim0 i)

theorem writeOne_readOne_obj (x : NObj n r M U 1 k) :
    (writeOne n r M U).f ((readOne n r M U).f x) = x :=
  NObj.ext (x.over 0) fun i => congrArg x.row (Subsingleton.elim 0 i)

theorem readZero_writeZero (z : (Z n r M U).A) :
    (readZero n r M U).linear ((writeZero n r M U).linear z) = z :=
  pair_linear_inverse (writeZero n r M U) (readZero n r M U) (fun _ _ => rfl) z

theorem writeZero_readZero (v : (N n r M U 0).A) :
    (writeZero n r M U).linear ((readZero n r M U).linear v) = v :=
  pair_linear_inverse (readZero n r M U) (writeZero n r M U)
    (fun _ x => writeZero_readZero_obj x) v

theorem readZero_injective (n r : ℕ) (M : Marks) (U : Set (E n)) :
    Function.Injective (readZero n r M U).linear := by
  intro x y h
  exact (writeZero_readZero x).symm.trans
    ((congrArg (writeZero n r M U).linear h).trans (writeZero_readZero y))

theorem readOne_writeOne (z : (Y n r M U).A) :
    (readOne n r M U).linear ((writeOne n r M U).linear z) = z :=
  pair_linear_inverse (writeOne n r M U) (readOne n r M U) (fun _ _ => rfl) z

theorem writeOne_readOne (v : (N n r M U 1).A) :
    (writeOne n r M U).linear ((readOne n r M U).linear v) = v :=
  pair_linear_inverse (readOne n r M U) (writeOne n r M U)
    (fun _ x => writeOne_readOne_obj x) v

theorem readOne_injective (n r : ℕ) (M : Marks) (U : Set (E n)) :
    Function.Injective (readOne n r M U).linear := by
  intro x y h
  exact (writeOne_readOne x).symm.trans
    ((congrArg (writeOne n r M U).linear h).trans (writeOne_readOne y))

end HTRange
