import TransportCore.PathsCubePolynomial

/-!
# A finite row of positioned coefficients

The auxiliary position differential is augmented, so a position
tuple of length one contributes at the empty tuple. We will read
that component as the erasure of the position lift.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Pos
open Refinement Refinement.Tuples
open Finsupp (single singleAddHom liftAddHom liftAddHom_apply_single)
open scoped Classical

abbrev Row (X A : Type) [Zero A] := List X →₀ A

variable {X Y A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def attach (a : A) : Raw X →+ Row X A :=
  FreeAbelianGroup.lift fun l => single l a

lemma attach_word (a : A) (l : List X) : attach a (word l) = single l a :=
  FreeAbelianGroup.lift_apply_of _ _

def tensor (w : Raw X) : A →+ Row X A where
  toFun a := attach a w
  map_zero' := by
    induction w using FreeAbelianGroup.induction_on with
    | zero => simp
    | add _ _ a b => simp only [map_add,a,b,zero_add]
    | neg _ a => simp only [map_neg,a,neg_zero]
    | of l => exact (attach_word 0 l).trans (Finsupp.single_zero _)
  map_add' a b := by
    induction w using FreeAbelianGroup.induction_on with
    | zero => simp
    | add _ _ h k => simp only [map_add,h,k];rw [add_add_add_comm]
    | neg _ h => simp only [map_neg,h,neg_add]
    | of l =>
      change attach _ (word l) = attach _ (word l)+attach _ (word l)
      rw [attach_word,attach_word,attach_word,Finsupp.single_add]

def pos (X A : Type) [AddCommGroup A] : Row X A →+ Row X A :=
  liftAddHom fun l => tensor (faces l)

lemma pos_single (l : List X) (a : A) :
    pos X A (single l a) = attach a (faces l) := by rw [pos,liftAddHom_apply_single];rfl

lemma pos_attach (a : A) (z : Raw X) :
    pos X A (attach a z) = attach a (boundary X z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | neg _ h => simp only [map_neg,h]
  | of l =>
    change pos _ _ (attach a (word l)) = attach a (boundary _ (word l))
    rw [attach_word,pos_single,boundary_word]

theorem pos_square (z : Row X A) : pos X A (pos X A z) = 0 := by
  apply each_eq ((pos X A).comp (pos X A)) 0
  intro l _
  rw [AddMonoidHom.comp_apply,pos_single,pos_attach,boundary_faces,map_zero,
    AddMonoidHom.zero_apply]

def move (f : X → Y) : Row X A →+ Row Y A := liftAddHom fun l => singleAddHom (l.map f)

lemma move_single (f : X → Y) (l : List X) (a : A) :
    move f (single l a) = single (l.map f) a := liftAddHom_apply_single _ _ _

lemma move_attach (f : X → Y) (a : A) (z : Raw X) :
    move f (attach a z) = attach a (reindex f z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | neg _ h => simp only [map_neg,h]
  | of l =>
    change move _ (attach a (word l)) = attach a (reindex _ (word l))
    rw [attach_word,move_single,reindex_word,attach_word]

lemma move_chain (f : X → Y) (z : Row X A) :
    pos Y A (move f z) = move f (pos X A z) := by
  apply each_eq ((pos Y A).comp (move f)) ((move f).comp (pos X A))
  intro l _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,move_single,pos_single,pos_single,
    move_attach,reindex_faces]

def vertical (X : Type) (f : A →+ B) : Row X A →+ Row X B :=
  liftAddHom fun l => (singleAddHom l).comp f

lemma vertical_single (f : A →+ B) (l : List X) (a : A) :
    vertical X f (single l a) = single l (f a) := liftAddHom_apply_single _ _ _

lemma vertical_attach (f : A →+ B) (a : A) (z : Raw X) :
    vertical X f (attach a z) = attach (f a) z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | neg _ h => simp only [map_neg,h]
  | of l =>
    change vertical _ f (attach a (word l)) = attach _ (word l)
    rw [attach_word,vertical_single,attach_word]

lemma vertical_chain (f : A →+ B) (z : Row X A) :
    pos X B (vertical X f z) = vertical X f (pos X A z) := by
  apply each_eq ((pos X B).comp (vertical X f)) ((vertical X f).comp (pos X A))
  intro l _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,vertical_single,pos_single,pos_single,
    vertical_attach]

lemma vertical_eval (f : A →+ B) (z : Row X A) (l : List X) :
    vertical X f z l = f (z l) := by
  induction z using Finsupp.induction with
  | zero => simp
  | single_add k a u _ _ h =>
    rw [map_add,Finsupp.add_apply,vertical_single,h,Finsupp.add_apply,map_add]
    by_cases e : l=k
    · subst k;rw [Finsupp.single_eq_same,Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne e,Finsupp.single_eq_of_ne e,map_zero]

lemma pos_nil (X : Type) (a : A) : pos X A (single [] a) = 0 := by
  rw [pos_single,faces_nil,map_zero]

lemma pos_point (x : X) (a : A) : pos X A (single [x] a) = single [] a := by
  rw [pos_single,faces_cons,faces_nil,map_zero,sub_zero,attach_word]

end FiniteOrderTools.Paths.Pos
