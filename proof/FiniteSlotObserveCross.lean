import FiniteSlotObserve

/-!
# Naturality of the mixed shuffle under arbitrary product tests
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Product
open Placement.Linear
open Placement.Linear.Model Refinement.Tuples

variable {M N L : Model} {A : Action M} {C : Action N} {n m : ℕ}
  (F : Product M N L) (T : Test A) (R : Test C)

lemma observe_mixed (x : M.obj n) (y : N.obj n) :
    (F.observe T R).linear (F.mix.mixed x y) =
      (factor _ _).mix.mixed (T.project.f x) (R.project.f y) := by
  rw [Pairing.mixed,map_sub,map_sub,Map.linear_red,Map.linear_red,Map.linear_red,
    F.observe_pair,F.observe_pair,F.observe_pair,T.project.based,R.project.based]
  rfl

lemma observe_paired (x : M.obj n) (y : N.obj m) (z) :
    (F.observe T R).linear (F.mix.paired x y z) =
      (factor _ _).mix.paired (T.project.f x) (R.project.f y) z := by
  rw [Pairing.paired,Pairing.paired,draw_target]
  congr 2
  funext j v
  rw [F.observe_mixed,T.project.pull,R.project.pull]

lemma observe_cross (x : M.A) (y : N.A) :
    (F.observe T R).linear (F.mix.cross x y) =
      (factor _ _).mix.cross (T.project.linear x) (R.project.linear y) := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ h => simp only [map_neg,AddMonoidHom.neg_apply,h]
  | add _ _ h k => simp only [map_add,AddMonoidHom.add_apply,h,k]
  | of x =>
    obtain ⟨n,x⟩ := x
    induction y using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ h => simp only [map_neg,h]
    | add _ _ h k => simp only [map_add,h,k]
    | of y =>
      obtain ⟨m,y⟩ := y
      change (F.observe T R).linear (F.mix.cross (gen x) (gen y)) =
        (factor _ _).mix.cross (T.project.linear (gen x)) (R.project.linear (gen y))
      rw [Pairing.cross_gen,Map.linear_gen,Map.linear_gen,Pairing.cross_gen,F.observe_paired]

lemma observe_diag {x y : L.obj n} (h : F.same T R x y) (z) :
    (F.observe T R).linear (F.mix.paired (F.first.f x) (F.second.f x) z) =
      (F.observe T R).linear (F.mix.paired (F.first.f y) (F.second.f y) z) := by
  rw [F.observe_paired,F.observe_paired,(T.project_eq _ _).mp h.1,(R.project_eq _ _).mp h.2]

lemma first_mixed (x : M.obj n) (y : N.obj n) : F.first.linear (F.mix.mixed x y) = 0 := by
  rw [Pairing.mixed,map_sub,map_sub,Map.linear_red,Map.linear_red,Map.linear_red,
    F.proj₁,F.proj₁,F.proj₁,red_base,sub_self,sub_zero]

lemma second_mixed (x : M.obj n) (y : N.obj n) : F.second.linear (F.mix.mixed x y) = 0 := by
  rw [Pairing.mixed,map_sub,map_sub,Map.linear_red,Map.linear_red,Map.linear_red,
    F.proj₂,F.proj₂,F.proj₂,red_base,sub_zero,sub_self]

end HaefligerThurston.FiniteSlot.Product
