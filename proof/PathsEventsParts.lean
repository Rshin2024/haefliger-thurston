import PathsEventsOutput

/-!
# Explicit integer and actor events

The position and nonsource bar faces act by scalar integers.
Only the first face acts by an actual actor, at the tail of its
own path. A positive arrow degree is allowed. Overlapping events
are added in the normalized actor group before applying the action.
-/

noncomputable section
namespace HaefligerThurston.Paths.Events
open Wall Refinement Refinement.Tuples
open Finsupp (single singleAddHom liftAddHom liftAddHom_apply_single)
open scoped Classical

variable {I K A M : Type} [Ring A] [AddCommGroup M] {D : DGA A} {L : Shape D}
  (E : Alphabet L K) (W : Left L M) (keep : I → Prop) {q : Index I K}

def integers (q : Index I K) : Finite I K ℤ :=
  position q.2 1 (Cube.ordinary Pos.Address (word q.1)) +
    sign _ (q.1.length+1) (install q.1 (E.rest keep (single q.2 1)))

def actor (q : Index I K) : Finite I K A :=
  sign _ (q.1.length+1) (install q.1 (E.first (regular L) I (single q.2 1)))

lemma actor_root (l : List Pos.Address) (i : I) : actor E (l,i,[]) = 0 := by
  change sign _ _ (install _ (E.first _ _ (root _ i 1))) = _
  rw [E.first_root,map_zero,map_zero]

lemma actor_step (l : List Pos.Address) (i : I) (k : K) (p : Key I K) :
    actor E (l,step i k p) = sign _ (l.length+1) (single (l,p) (E.atom k)) := by
  change sign _ _ (install _ (E.first _ _ (single (step i k p) 1))) = _
  rw [← E.prepend_single,E.first_prepend,post_single,install_one]
  change sign _ _ (single _ (E.atom k*1)) = _
  rw [mul_one]

lemma position_scalar (p : Key I K) (z : M) (l : Raw Pos.Address) (v : Index I K) :
    position p z l v = position p (1:ℤ) l v • z := by
  induction l using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ h => rw [map_neg,map_neg,Finsupp.neg_apply,Finsupp.neg_apply,h,neg_smul]
  | add _ _ h k =>
    rw [map_add,map_add,Finsupp.add_apply,Finsupp.add_apply,h,k,add_smul]
  | of t =>
    change position p z (word t) v = position p (1:ℤ) (word t) v • z
    rw [position_one,position_one]
    by_cases b : v=(t,p)
    · subst v;rw [Finsupp.single_eq_same,Finsupp.single_eq_same,one_smul]
    rw [Finsupp.single_eq_of_ne b,Finsupp.single_eq_of_ne b,zero_smul]

lemma installed_rest (p : Key I K) (z : M) (l : List Pos.Address) (v : Index I K) :
    install l (E.rest keep (single p z)) v = install l (E.rest keep (single p (1:ℤ))) v • z := by
  have a := rest_map E keep (scale z) (single p (1:ℤ))
  rw [post_single,show scale z 1=z from one_smul _ _] at a
  rw [a]
  change single l (post I K (scale z) _) v.1 v.2 = single l (E.rest keep (single p (1:ℤ))) v.1 v.2 • z
  by_cases e : v.1=l
  · rw [e,Finsupp.single_eq_same,Finsupp.single_eq_same,post_apply];rfl
  rw [Finsupp.single_eq_of_ne e,Finsupp.single_eq_of_ne e,Finsupp.zero_apply,Finsupp.zero_apply,
    zero_smul]

lemma sign_eval (n : ℕ) (z : I →₀ M) (i : I) :
    sign _ n z i = sign _ n (z i) := sign_natural n (Finsupp.applyAddHom i) z

lemma sign_smul (n : ℕ) (a : ℤ) (z : M) : sign _ n (a • z) = sign _ n a • z :=
  (sign_natural n (scale z) a).symm

lemma column_parts (q u : Index I K) :
    column E keep q u = integers E keep q u • (1:A) + actor E q u := by
  rw [column,horizontal,paths,integers,actor,map_add,map_add,Finsupp.add_apply,Finsupp.add_apply,
    Finsupp.add_apply,position_scalar,add_smul,sign_eval,sign_eval,sign_eval,installed_rest,
    sign_smul]
  abel

lemma entry (h : live keep q) (u : Index I K) :
    (matrix E keep).row q u = integers E keep q u • (1:A) + actor E q u := by
  change row E keep q u = _
  rw [row_eq E keep h,column_parts]

lemma acted (h : live keep q) (u : Index I K) (z : M) :
    W.act ((matrix E keep).row q u) z =
      integers E keep q u • z + W.act (actor E q u) z := by
  rw [entry E keep h,map_add,AddMonoidHom.add_apply,map_zsmul,AddMonoidHom.smul_apply,W.unit]

lemma run_at (h : live keep q) (u : Index I K) (z : M) :
    W.run (matrix E keep) (single q z) u =
      single q (sign _ (height E q) (W.d z)) u +
      (integers E keep q u • z + W.act (actor E q u) z) := by
  rw [W.run_single,Finsupp.add_apply,W.attach_apply,acted E W keep h]

end HaefligerThurston.Paths.Events
