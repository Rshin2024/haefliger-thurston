import Range.MPairBasic
import Range.MHorizontal

/-! The first two horizontal boundaries on the usual marked models. -/
noncomputable section
namespace HTRange
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {n r k : ℕ} {M : Marks} {U : Set (E n)}

/-- The augmentation is the quotient by changes of exterior base. -/
theorem readZero_hd (x : (N n r M U 1).A) :
    (readZero n r M U).linear (hd n r M U 0 x) =
      (q n r M U).linear ((readOne n r M U).linear x) := by
  apply Model.on_gen (f := (readZero n r M U).linear.comp (hd n r M U 0))
    (g := (q n r M U).linear.comp (readOne n r M U).linear)
  intro j y
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    hd_zero_gen_obj y,
    Model.Map.linear_gen, Model.Map.linear_gen, Model.Map.linear_gen]
  exact congrArg (Model.gen (M := Z n r M U)) (NObj.over y 0).symm

theorem hd_writeOne (z : (Y n r M U).A) :
    hd n r M U 0 ((writeOne n r M U).linear z) =
      (writeZero n r M U).linear ((q n r M U).linear z) := by
  apply readZero_injective
  rw [readZero_hd, readOne_writeOne, readZero_writeZero]

/-- On a pair, read the second variant minus the first. -/
theorem readOne_hd_gen (x : NObj n r M U 2 k) :
    (readOne n r M U).linear (hd n r M U 1 (Model.gen (M := N n r M U 2) x)) =
      Model.gen (M := Y n r M U) (x.row 1) - Model.gen (M := Y n r M U) (x.row 0) := by
  rw [hd_one_gen x, map_sub]
  exact congrArg₂ (fun a b : (Y n r M U).A => a - b)
    ((readOne n r M U).linear_gen (x.del 0)) ((readOne n r M U).linear_gen (x.del 1))

theorem pair_q_onto {z : (Z n r M U).A} (hz : z ∈ (Z n r M U).grade k) :
    ∃ y ∈ (Y n r M U).grade k, (q n r M U).linear y = z := by
  obtain ⟨x, hx, h⟩ := hd_onto ((writeZero n r M U).grade hz)
  refine ⟨(readOne n r M U).linear x, (readOne n r M U).grade hx, ?_⟩
  rw [← readZero_hd, h, readZero_writeZero]

end HTRange
