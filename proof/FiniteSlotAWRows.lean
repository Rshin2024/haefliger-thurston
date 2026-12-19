import FiniteSlotAWFixed

/-!
# The mixed homotopy preserves arbitrary selected rows

Partition a finite row by its observed second coordinate. Each part
still lies in both kernels, since both relevant tests determine that
coordinate. Apply the first-factor primitive to each complete row.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement

variable {M N L : Model} {A : Action M} {C : Action N} {Y J : Type} {n p : ℕ}

lemma decompose_by (f : L.obj n → Y) {z : L.A} (hz : z ∈ L.block n) :
    ∃ s : Finset Y, ∑ a ∈ s, select (fun x => f x = a) z = z := by
  classical
  obtain ⟨F,hF,e⟩ := block_finite hz
  let s := (hF.image f).toFinset
  refine ⟨s,?_⟩
  rw [← AddMonoidHom.finsetSum_apply]
  apply eq_of_span (g:=AddMonoidHom.id _) _ e
  rintro _ ⟨x,hx,rfl⟩
  rw [AddMonoidHom.finsetSum_apply,Finset.sum_eq_single_of_mem (f x)
    ((hF.image f).mem_toFinset.mpr ⟨x,hx,rfl⟩),select_pos (P:=fun y => f y = f x) (x:=x) rfl,AddMonoidHom.id_apply]
  exact fun _ _ h => select_neg (Ne.symm h)

namespace Product

variable (F : Product M N L) {P : M.A →+ M.A} {Q : Equations A J} {B : Faces M} {z : L.A}

theorem sweep_sheet (hp : Q.Primitive B p P) (j : J) (R : Test C)
    (hz : z ∈ F.support B p) (he : z ∈ F.ker Q.compact (Test.exactly C) p)
    (hs : z ∈ F.ker (Q.sheet j) R p) : F.sweep P z ∈ F.ker (Q.sheet j) R (p+1) := by
  refine (F.ker_iff _ _).mpr ⟨F.ker_grade (F.sweep_kernel C hp hz he),?_⟩
  rw [F.sweep_eq,map_add,((F.ker_iff _ _).mp (F.diag_kernel _ _ hs)).2,add_zero]
  let f := fun x : L.obj p => R.project.f (F.second.f x)
  obtain ⟨s,e⟩ := decompose_by f (F.ker_block he)
  rw [← e,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro a _
  let V := fun x => f x = a
  apply F.project_fix_zero hp j R a
  · exact select_mem V (F.ker_block he)
  · exact span_mono (fun _ hx => hx.1) (select_both V hz)
  · apply select_pairs _ he
    intro x y h
    have e : f x = f y := congrArg R.project.f (show F.second.f x = F.second.f y from h.2)
    exact show (f x = a ↔ f y = a) from by rw [e]
  apply select_pairs _ hs
  intro x y h
  have e : f x = f y := (R.project_eq _ _).mp h.2
  exact show (f x = a ↔ f y = a) from by rw [e]

end Product
end HaefligerThurston.FiniteSlot
