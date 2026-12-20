import WallRechart
import WallCentralProjection

/-! A vertical homotopy wholly inside the kernel of the base projection. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {Z B G I J : Type} [Monoid Z] [Monoid B] [Monoid G]
    {h : I → ℕ} {l : J → ℕ} {n m k p r q : ℕ}

namespace Coords
variable (C : Coords Z B G) {X : Matrix (shape Z) h} {s : Mark X}
    {A : Contraction s} {x : Col I Z} {y : Normal B} {z : Col I G}

open SplitColumns

def project := (Tensor.proj Z B).pull C.split

lemma onto_vanish (a : Normal (Z × B)) :
    induced Prod.snd ((Tensor.proj Z B).K a) = 0 := by
  let f := fun _ : Z => (1:Z)
  let g : B → B := id
  have t : (Tensor.proj Z B).Respects (Tensor.proj Z B) (Prod.map f g) :=
    Projector.Respects.join (F:=.unit Z) (P:=.unit Z) (G:=.unit B) (Q:=.unit B)
      (fun _ => rfl) (fun _ => rfl)
  have u : induced (Prod.map f g) a ∈ (Tensor.proj Z B).fixed := by
    have e : induced (Prod.map f g) a = pair (simplex [1]) (induced Prod.snd a) := by
      rw [single_pair,induced_comp]
      rfl
    rw [e,Projector.fixed_iff]
    exact Projector.join_pair (.unit _) (.unit _) _ _
  have h := congrArg (induced Prod.snd)
    ((t.K a).trans ((Tensor.proj Z B).K_off u))
  rw [map_zero,induced_comp] at h
  exact h

lemma project_zero (x : Normal G) : induced C.lower (C.project.K x) = 0 := by
  have v := ((Tensor.proj Z B).respects_pull C.split).K x
  change induced C.split (C.project.K x) = _ at v
  have e := congrArg (induced Prod.snd) v
  rw [induced_comp,show (Prod.snd : Z × B → B) ∘ C.split = C.lower from funext C.proj,
    onto_vanish] at e
  exact e

lemma projection_off (s : Mark X) (z : Col I G) :
    C.ontoBase s (vertical C.project h z) = 0 := by
  rw [onto_val,v_entry,sign_natural,project_zero,map_zero]

lemma projected_stack (x : Col I Z) (b : Normal B) : C.stack x b ∈ image C.project I := by
  induction x using Finsupp.induction with
  | zero => rw [map_zero,AddMonoidHom.zero_apply];exact AddSubgroup.zero_mem _
  | single_add i a _ _ _ ih =>
    rw [map_add,AddMonoidHom.add_apply,stack_one]
    apply AddSubgroup.add_mem _ _ ih
    apply pieces_single
    apply Projector.fixed_iff.mpr
    rw [project,Projector.pull_val,induce_forth,Tensor.proj,Projector.join_pair]
    rfl

end Coords
end HaefligerThurston.Wall.Tuples
