import DerivativeCube
import OrthoBar

/-!
# Surjectivity on the actual homotopy sets

On a cube with constant boundary the prescribed comparison paths are
constant too. Lifting therefore gives a homotopy relative to the boundary.
-/
noncomputable section
namespace HaefligerThurston.DerivativeLift
open scoped Topology unitInterval
open Cells Geometric.OrthoBar
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {f : C(X,Y)} {i d : ℕ} {x : X}

lemma disk (hf : Fills (finish f) d) (hi : i ≤ d)
    (b : C(Cell i,Y)) (a : C(Skin i,X)) (ha : ∀ z, f (a z) = b (inc i z)) :
    ∃ (u : C(Cell i,X)) (K : C(Cell i,C(I,Y))),
      (∀ t, K t 0 = f (u t) ∧ K t 1 = b t) ∧
      ∀ z, u (inc i z) = a z ∧ ∀ s, K (inc i z) s = f (a z) := by
  let e : C(Skin i,Total f) :=
    ⟨fun t => ⟨(a t,ContinuousMap.const _ (f (a t))),rfl⟩,by
      apply Continuous.subtype_mk
      refine a.continuous.prodMk ?_
      fun_prop⟩
  obtain ⟨w,hw,kw⟩ := hf i hi b e ha
  refine ⟨⟨fun t => (w t).val.1,w.continuous.subtype_val.fst⟩,
    ⟨fun t => (w t).val.2,w.continuous.subtype_val.snd⟩,
    fun t => ⟨(w t).property,kw t⟩,?_⟩
  intro z
  exact ⟨congrArg (fun t : Total f => t.val.1) (hw z),
    fun s => congrArg (fun t : Total f => t.val.2 s) (hw z)⟩

lemma represent (hf : Fills (finish f) d) (hi : i ≤ d)
    (p : GenLoop (Fin i) Y (f x)) :
    ∃ u : GenLoop (Fin i) X x, GenLoop.Homotopic (cubeMap f rfl u) p := by
  let b := p.val.comp (cube i)
  have e (z : Skin i) : f x = b (inc i z) :=
    (p.property _ (cube_edge (inc i z) z.property)).symm
  obtain ⟨u,K,h,g⟩ := disk hf hi b (ContinuousMap.const _ x) e
  let a : GenLoop (Fin i) X x :=
    ⟨u.comp (cell i),fun t ht => (g ⟨(cell i t).val,cell_edge t ht⟩).1⟩
  refine ⟨a,⟨?_⟩⟩
  exact {
    toFun := fun z => K (cell i z.2) z.1
    continuous_toFun := (K.continuous.comp ((cell i).continuous.comp continuous_snd)).eval
      continuous_fst
    map_zero_left := fun t => (h (cell i t)).1
    map_one_left := fun t => (h (cell i t)).2.trans (congrArg p.val (cube_cell t))
    prop' := fun s t ht =>
      ((g ⟨(cell i t).val,cell_edge t ht⟩).2 s).trans (congrArg f (a.property t ht)).symm }

theorem onto (hf : Fills (finish f) d) (hi : i ≤ d) (x : X) :
    Function.Surjective (classes (x:=x) f rfl i) := by
  intro z
  obtain ⟨p,rfl⟩ := Quotient.exists_rep z
  obtain ⟨a,h⟩ := represent hf hi p
  exact ⟨⟦a⟧,Quotient.sound h⟩

end HaefligerThurston.DerivativeLift
