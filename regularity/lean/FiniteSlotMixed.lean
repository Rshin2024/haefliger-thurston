import FiniteSlotObserveCross

/-!
# Both projections kill the homotopy for any first-factor operator
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear Placement.Linear.Model Refinement.Tuples

variable {M N L : Model} {n m : ℕ}

namespace Relative

variable (F : Placement.Linear.Pairing M N L) {D : AddSubgroup L.A}

lemma paired_mem (h : ∀ k (x : M.obj k) (y : N.obj k), F.mixed x y ∈ D)
    (x : M.obj n) (a : N.obj m) (z) : F.paired x a z ∈ D := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero];exact D.zero_mem
  | neg _ ih => rw [map_neg];exact D.neg_mem ih
  | add _ _ ih ik => rw [map_add];exact D.add_mem ih ik
  | of l =>
    change F.paired x a (word l) ∈ D
    cases l with
    | nil => rw [Pairing.paired,draw_empty];exact D.zero_mem
    | cons u v =>
      obtain ⟨w,hw⟩ := AffinePlot.Stairs.vector_of_length (u::v) (List.length_cons ..)
      rw [← hw,Pairing.paired,draw_vector]
      exact h _ _ _

lemma cross_mem (h : ∀ k (x : M.obj k) (y : N.obj k), F.mixed x y ∈ D)
    (x : M.A) (a : N.A) : F.cross x a ∈ D := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero,AddMonoidHom.zero_apply];exact D.zero_mem
  | neg _ ih => rw [map_neg,AddMonoidHom.neg_apply];exact D.neg_mem ih
  | add _ _ ih ik => rw [map_add,AddMonoidHom.add_apply];exact D.add_mem ih ik
  | of x =>
    obtain ⟨n,x⟩ := x
    induction a using FreeAbelianGroup.induction_on with
    | zero => rw [map_zero];exact D.zero_mem
    | neg _ ih => rw [map_neg];exact D.neg_mem ih
    | add _ _ ih ik => rw [map_add];exact D.add_mem ih ik
    | of a =>
      obtain ⟨m,a⟩ := a
      change F.cross (gen x) (gen a) ∈ D
      rw [Pairing.cross_gen]
      exact paired_mem _ h _ _ _

lemma trace_mem (h : ∀ k (x : M.obj k) (y : N.obj k), F.mixed x y ∈ D)
    (P : M.A →+ M.A) (x : M.obj n) (a : N.obj n) : trace F P x a ∈ D := by
  rw [trace_eq]
  refine D.add_mem ?_ (paired_mem F h _ _ _)
  apply Cut.run_mem
  exact fun _ _ _ _ => cross_mem _ h _ _

end Relative

namespace Product

variable (F : Product M N L)

def axis₁ : Map M L where
  f x := F.mix.pair x (N.base _)
  based n := F.mix.based n
  pull x f := by rw [F.mix.natural,N.base_pull]

def axis₂ : Map N L where
  f y := F.mix.pair (M.base _) y
  based n := F.mix.based n
  pull y f := by rw [F.mix.natural,M.base_pull]

def sweep (P : M.A →+ M.A) : L.A →+ L.A :=
  Model.extend (fun _ x => Relative.trace F.mix P (F.first.f x) (F.second.f x))

lemma sweep_gen (P : M.A →+ M.A) (x : L.obj n) :
    F.sweep P (gen x) = Relative.trace F.mix P (F.first.f x) (F.second.f x) := extend_gen _ _

lemma sweep_sides (P : M.A →+ M.A) (z : L.A) :
    F.first.linear (F.sweep P z) = 0 ∧ F.second.linear (F.sweep P z) = 0 := by
  change F.sweep P z ∈ F.first.linear.ker ⊓ F.second.linear.ker
  induction z using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero];exact AddSubgroup.zero_mem _
  | neg _ ih => rw [map_neg];exact AddSubgroup.neg_mem _ ih
  | add _ _ ih ik => rw [map_add];exact AddSubgroup.add_mem _ ih ik
  | of x =>
    obtain ⟨n,x⟩ := x
    rw [show FreeAbelianGroup.of (Sigma.mk n x) = gen x from rfl,F.sweep_gen]
    exact Relative.trace_mem F.mix (D:=F.first.linear.ker ⊓ F.second.linear.ker) (fun _ x a => ⟨F.first_mixed x a,F.second_mixed x a⟩) _ _ _

lemma mixed_formula (x : L.obj n) : F.mix.mixed (F.first.f x) (F.second.f x) =
    red x - F.axis₁.linear (red (F.first.f x)) - F.axis₂.linear (red (F.second.f x)) := by
  rw [Pairing.mixed,F.reconstruct,Map.linear_red,Map.linear_red]
  rfl

end Product
end HaefligerThurston.FiniteSlot
