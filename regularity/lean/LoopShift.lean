import Mathlib.Topology.Homotopy.HomotopyGroup

/-! The index shift on actual based homotopy groups, including
degree zero, by currying cubes and comparing relative homotopies. -/
noncomputable section
namespace HaefligerThurston.LoopComparison
open scoped unitInterval Topology
variable {N : Type} {X : Type} [TopologicalSpace X] {x : X}

lemma joined (f g : GenLoop N X x) : GenLoop.Homotopic f g ↔ Joined f g := by
  constructor
  · rintro ⟨H⟩
    refine ⟨{
      toFun := fun t => ⟨H.curry t, fun y hy => (H.eq_fst t hy).trans (GenLoop.boundary f y hy)⟩
      continuous_toFun := H.curry.continuous.subtype_mk _
      source' := GenLoop.ext _ _ (fun y => H.apply_zero y)
      target' := GenLoop.ext _ _ (fun y => H.apply_one y) }⟩
  rintro ⟨p⟩
  let w : C(I,C(I^N,X)) := ⟨fun t => (p t).val,p.continuous.subtype_val⟩
  refine ⟨{
    toFun := fun z => (p z.1) z.2
    continuous_toFun := w.uncurry.continuous
    map_zero_left := fun y => congrArg (fun q : GenLoop N X x => q y) p.source
    map_one_left := fun y => congrArg (fun q : GenLoop N X x => q y) p.target
    prop' := fun t y hy => (GenLoop.boundary (p t) y hy).trans (GenLoop.boundary f y hy).symm }⟩

def shift (x : X) (n k : ℕ) :
    π_ k (GenLoop (Fin n) X x) GenLoop.const ≃ π_ (k+n) X x := by
  let e := (GenLoop.genLoopGenLoopEquiv (M:=Fin k) (N:=Fin n) x).trans
    (GenLoop.congr x (finSumFinEquiv (m:=k) (n:=n)))
  refine Quotient.congr e.toEquiv ?_
  intro a b
  change GenLoop.Homotopic a b ↔ GenLoop.Homotopic (e a) (e b)
  rw [joined,joined]
  refine ⟨fun z => z.map e.continuous,fun z => ?_⟩
  simpa only [e.symm_apply_apply] using z.map e.symm.continuous

end HaefligerThurston.LoopComparison
