import FiniteSlotSuccessor
import PlaceAWBinary

/-!
# Alexander--Whitney on marked differences

Use an arbitrary first-factor operator in the shuffle formula. It
will satisfy a primitive equation only on the marked differences of
the finite face set in use.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Relative
open Placement.Linear
open Placement.Linear.Model
open Refinement (sign)
open Refinement.Tuples FreeAbelianGroup
open AffinePlot.Stairs (vector_of_length)

variable {X G : Type} [AddCommGroup G]

lemma run_sub (F H : Cut.Pair X G) (u v : List X) :
    Cut.run (F-H) u v = Cut.run F u v - Cut.run H u v := by
  induction v generalizing u with
  | nil => simp [Cut.run]
  | cons i l ih =>
    rw [Cut.run,Cut.run,Cut.run,ih]
    simp only [Pi.sub_apply]
    abel

lemma delta_sub (F H : Cut.Pair X G) (u v : List X) :
    Cut.delta (F-H) u v = Cut.delta F u v - Cut.delta H u v := by
  have e (z) : Cut.fst (F-H) v z = Cut.fst F v z - Cut.fst H v z := by
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ ih => simp only [map_neg,ih]; abel
    | add _ _ ih ik => simp only [map_add,ih,ik]; abel
    | of l =>
      change Cut.fst _ _ (word l) = _ - _
      rw [Cut.fst_word]
      exact congrArg₂ (· - ·) (Cut.fst_word F l v).symm (Cut.fst_word H l v).symm
  have f (z) : Cut.snd (F-H) u z = Cut.snd F u z - Cut.snd H u z := by
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ ih => simp only [map_neg,ih]; abel
    | add _ _ ih ik => simp only [map_add,ih,ik]; abel
    | of l =>
      change Cut.snd _ _ (word l) = _ - _
      rw [Cut.snd_word]
      exact congrArg₂ (· - ·) (Cut.snd_word F u l).symm (Cut.snd_word H u l).symm
  rw [Cut.delta,Cut.delta,Cut.delta,e,f,map_sub,sub_add_sub_comm]

lemma run_delta_sub (F H : Cut.Pair X G) (u v : List X) :
    Cut.run (Cut.delta (F-H)) u v =
      Cut.run (Cut.delta F) u v - Cut.run (Cut.delta H) u v := by
  have e : Cut.delta (F-H) = Cut.delta F - Cut.delta H := funext fun s =>
    funext fun t => delta_sub _ _ _ _
  rw [e,run_sub]

variable {M N L : Model} {n m p : ℕ}
  (F : Placement.Linear.Pairing M N L) (P : M.A →+ M.A)

def aux (x : M.obj n) (y : N.obj n) : Cut.Pair (Fin (n+1)) L.A := fun u v =>
  F.cross (P (Model.simplex x (word u))) (Model.simplex y (word v))

lemma aux_left (x : M.obj n) (y : N.obj n) (v : List (Fin (n+1))) (z) :
    Cut.fst (aux F P x y) v z =
      F.cross (P (Model.simplex x z)) (Model.simplex y (word v)) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih]
  | add _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik]
  | of l => exact Cut.fst_word _ _ _

lemma aux_right (x : M.obj n) (y : N.obj n) (u : List (Fin (n+1))) (z) :
    Cut.snd (aux F P x y) u z =
      F.cross (P (Model.simplex x (word u))) (Model.simplex y z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l => exact Cut.snd_word _ _ _

lemma aux_delta (x : M.obj n) (y : N.obj n) (u v : List (Fin (n+1))) :
    Cut.delta (aux F P x y) u v =
      F.cross (P (M.d (Model.simplex x (word u)))) (Model.simplex y (word v)) +
      sign _ (u.length-1) (F.cross (P (Model.simplex x (word u)))
        (N.d (Model.simplex y (word v)))) := by
  rw [Cut.delta,aux_left,aux_right,simplex_d,simplex_d,boundary_word,boundary_word]

lemma aux_change (x : M.obj n) (y : N.obj n) (v : Fin (m+1) → Fin (n+1))
    (u l : List (Fin (m+1))) :
    aux F P (M.pull x v) (N.pull y v) u l = aux F P x y (u.map v) (l.map v) := by
  rw [aux,aux,← simplex_map,← simplex_map,reindex_word,reindex_word]

lemma aux_sub (x y : M.obj n) (a : N.obj n) (u v : List (Fin (n+1))) :
    aux F P x a u v - aux F P y a u v =
      F.cross (P (Model.simplex x (word u) - Model.simplex y (word u)))
        (Model.simplex a (word v)) := by
  rw [map_sub,map_sub,AddMonoidHom.sub_apply]
  rfl

lemma empty_right (x : M.obj n) (a : N.obj n) (u : List (Fin (n+1))) :
    aux F P x a u [] = 0 := by
  rw [aux,show Model.simplex a (word []) = 0 from Placement.Linear.draw_empty _,map_zero]

lemma empty_left (x : M.obj n) (a : N.obj n) (u : List (Fin (n+1))) :
    aux F P x a [] u = 0 := by
  rw [aux,show Model.simplex x (word []) = 0 from Placement.Linear.draw_empty _,map_zero,map_zero,
    AddMonoidHom.zero_apply]

end HaefligerThurston.FiniteSlot.Relative
