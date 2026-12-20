import Range.PFlag
import Range.TCell

/-! A flag is determined by its objects and the arrows on comparable pairs. -/
noncomputable section
namespace HTRange

variable {p B h : ℕ}

private def flagCode (α : Flag p B h) :
    Σ obj : Fin (h+1) → Shape p B,
      ∀ e : {ij : Fin (h+1) × Fin (h+1) // ij.1 ≤ ij.2},
        Arrow (obj e.val.1) (obj e.val.2) :=
  ⟨α.obj, fun e => α.arrow _ _ e.property⟩

private theorem flagCode_injective : Function.Injective (@flagCode p B h) := by
  rintro ⟨U, f, _, _, _⟩ ⟨V, g, _, _, _⟩ he
  have hUV : U = V := congrArg Sigma.fst he
  subst V
  have arrows := eq_of_heq (Sigma.mk.inj he).2
  have hfg : f = g := by
    funext i j hij
    exact congrFun arrows ⟨(i,j), hij⟩
  subst g
  rfl

instance flagFintype (p B h : ℕ) : Fintype (Flag p B h) :=
  Fintype.ofInjective flagCode flagCode_injective

end HTRange
