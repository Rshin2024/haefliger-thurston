import DerivativeMoving

/-!
# A lift over a relative CW pair

The prescribed map on the base of the pair and its entire comparison
path are retained, including their original parametrizations.
-/
noncomputable section
namespace HaefligerThurston.DerivativeLift
open scoped Topology unitInterval
open Cells Set Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [T2Space Z] {f : X → Y} {d : ℕ}
  {A : Set Z} [RelCWComplex (univ : Set Z) A]

theorem pair (e₀ : Total f) (hf : Fills (finish f) d)
    (h : Bound (univ : Set Z) d) (b : C(Z,Y)) (a : C(↥A,X)) (H : C(↥A,C(I,Y)))
    (e : ∀ z : A, H z 0 = f (a z) ∧ H z 1 = b z) :
    ∃ (u : C(Z,X)) (K : C(Z,C(I,Y))),
      (∀ z, K z 0 = f (u z) ∧ K z 1 = b z) ∧
      ∀ z : A, u z = a z ∧ K z = H z := by
  let g : C(↥A,Total f) :=
    ⟨fun z => ⟨(a z,H z),(e z).1⟩,by
      apply Continuous.subtype_mk
      exact a.continuous.prodMk H.continuous⟩
  let t : Z → Total f := Function.extend Subtype.val g (fun _ => e₀)
  have et (z : A) : t z = g z := Subtype.val_injective.extend_apply g _ z
  have hc : ContinuousOn t A := continuousOn_iff_continuous_domRestrict.mpr
    (g.continuous.congr fun z => (et z).symm)
  have he : Extends A (finish f) b t := by
    refine ⟨hc,?_⟩
    intro z hz
    exact (congrArg (finish f) (et ⟨z,hz⟩)).trans (e ⟨z,hz⟩).2
  obtain ⟨w,hw,c,k⟩ := Cells.lift h hf b.continuous.continuousOn he
  have cw := continuousOn_univ.mp c
  refine ⟨⟨fun z => (w z).val.1,cw.subtype_val.fst⟩,
    ⟨fun z => (w z).val.2,cw.subtype_val.snd⟩,
    fun z => ⟨(w z).property,k z (mem_univ _)⟩,?_⟩
  intro z
  have h₁ : w z = g z := (hw z.property).trans (et z)
  exact ⟨congrArg (fun t : Total f => t.val.1) h₁,
    congrArg (fun t : Total f => t.val.2) h₁⟩

end HaefligerThurston.DerivativeLift
