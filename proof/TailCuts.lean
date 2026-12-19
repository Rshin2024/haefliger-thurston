import TailInner

/-!
# Alexander–Whitney cuts tested on arbitrary functions

The extra endpoint terms in the boundary identity are retained, so this
calculation applies to both augmented raw chains and ordinary chains.
-/

namespace HaefligerThurston.Tail

open Refinement Refinement.Tuples

variable {X Y U V A B : Type} [AddCommGroup A] [AddCommGroup B]

inductive Cut : List (X × Y) → List X → List Y → Prop
  | here (p : X × Y) (ts : List (X × Y)) : Cut (p::ts) [p.1] (p.2::ts.map Prod.snd)
  | later (p : X × Y) {ts us vs} (h : Cut ts us vs) : Cut (p::ts) (p.1::us) vs

namespace Cut

variable {ts : List (X × Y)} {us : List X} {vs : List Y}

lemma length (h : Cut ts us vs) : us.length + vs.length = ts.length + 1 := by
  induction h with
  | here => simp; omega
  | later _ _ ih => simp only [List.length_cons] at *; omega

lemma left_ne (h : Cut ts us vs) : us ≠ [] := by cases h <;> simp

lemma right_ne (h : Cut ts us vs) : vs ≠ [] := by
  induction h with
  | here => simp
  | later _ _ ih => exact ih

lemma left_pos (h : Cut ts us vs) : 0 < us.length := List.length_pos_iff.mpr h.left_ne

lemma right_pos (h : Cut ts us vs) : 0 < vs.length := List.length_pos_iff.mpr h.right_ne

lemma constant (h : Cut ts us vs) (e : us.length = 1) : vs = ts.map Prod.snd := by
  cases h with
  | here => rfl
  | later _ p =>
    have hp := p.left_pos
    rw [List.length_cons] at e
    omega

lemma degenerate (h : Cut ts us vs) (ht : Degenerate ts) :
    Degenerate us ∨ Degenerate vs := by
  induction h with
  | here => exact Or.inr (ht.map Prod.snd)
  | later p h ih =>
    cases ht with
    | repeated =>
      cases h with
      | here => exact Or.inl (.repeated _ _)
      | later => exact Or.inl (.repeated _ _)
    | extend _ ht =>
      rcases ih ht with e|e
      · exact Or.inl (.extend _ e)
      · exact Or.inr e

lemma steps_prefix (h : Cut ts us vs) (w : X × Y) :
    steps id (w.2 :: vs) ≤ steps Prod.snd (w :: ts) := by
  induction h with
  | here p ts =>
    have e := steps_map_eq (Prod.snd : X × Y → Y) id Prod.snd (fun _ _ => Iff.rfl)
      (w::p::ts)
    rw [List.map_cons,List.map_cons] at e
    exact le_of_eq e
  | later p h ih =>
    exact le_trans ih ((steps_face Prod.snd (Face.drop p _)).2 w)

lemma steps_suffix (h : Cut ts us vs) : steps id vs ≤ steps Prod.snd ts := by
  induction h with
  | here p ts =>
    have e := steps_map_eq (Prod.snd : X × Y → Y) id Prod.snd (fun _ _ => Iff.rfl) (p::ts)
    rw [List.map_cons] at e
    exact le_of_eq e
  | later p h ih => exact le_trans ih (steps_face Prod.snd (Face.drop p _)).1

end Cut

def cuts : (List X → List Y → A) → List (X × Y) → A
  | _,[] => 0
  | r,p::ts => r [p.1] (p.2 :: ts.map Prod.snd) + cuts (fun us => r (p.1 :: us)) ts

@[simp] lemma cuts_nil (r : List X → List Y → A) : cuts r [] = 0 := rfl

lemma cuts_cons (r : List X → List Y → A) (p : X × Y) (ts : List (X × Y)) :
    cuts r (p::ts) = r [p.1] (p.2 :: ts.map Prod.snd) + cuts (fun us => r (p.1 :: us)) ts := rfl

lemma cuts_mem {r : List X → List Y → A} {ts : List (X × Y)} {S : AddSubgroup A}
    (h : ∀ us vs, Cut ts us vs → r us vs ∈ S) : cuts r ts ∈ S := by
  induction ts generalizing r with
  | nil => exact S.zero_mem
  | cons p ts ih =>
    rw [cuts_cons]
    exact S.add_mem (h _ _ (.here _ _)) (ih (fun _ _ hc => h _ _ (.later p hc)))

lemma cuts_zero {r : List X → List Y → A} {ts : List (X × Y)}
    (h : ∀ us vs, Cut ts us vs → r us vs = 0) : cuts r ts = 0 :=
  AddSubgroup.mem_bot.mp (cuts_mem (fun _ _ c => AddSubgroup.mem_bot.mpr (h _ _ c)))

lemma cuts_congr {r s : List X → List Y → A} {ts : List (X × Y)}
    (h : ∀ us vs, Cut ts us vs → r us vs = s us vs) : cuts r ts = cuts s ts := by
  induction ts generalizing r s with
  | nil => rfl
  | cons p ts ih =>
    rw [cuts_cons,cuts_cons s,h _ _ (.here p ts)]
    exact congrArg (_ + ·) (ih (fun _ _ hc => h _ _ (.later p hc)))

lemma cuts_map (f : A →+ B) (r : List X → List Y → A) (ts : List (X × Y)) :
    f (cuts r ts) = cuts (fun us vs => f (r us vs)) ts := by
  induction ts generalizing r with
  | nil => exact map_zero f
  | cons p ts ih => rw [cuts_cons,map_add,ih,cuts_cons]

lemma cuts_reindex (u : X → U) (v : Y → V) (r : List U → List V → A) (ts : List (X × Y)) :
    cuts r (ts.map (Prod.map u v)) = cuts (fun us vs => r (us.map u) (vs.map v)) ts := by
  induction ts generalizing r with
  | nil => rfl
  | cons p ts ih =>
    rw [List.map_cons,cuts_cons,ih,cuts_cons,List.map_cons,List.map_cons,List.map_map,List.map_map]
    rfl

lemma cuts_sub (r s : List X → List Y → A) (ts : List (X × Y)) :
    cuts (fun us vs => r us vs - s us vs) ts = cuts r ts - cuts s ts := by
  induction ts generalizing r s with
  | nil => simp
  | cons p ts ih =>
    rw [cuts_cons,cuts_cons r,cuts_cons s,ih (fun us => r (p.1 :: us)) (fun us => s (p.1 :: us))]
    abel

lemma cuts_add (r s : List X → List Y → A) (ts : List (X × Y)) :
    cuts (fun us vs => r us vs + s us vs) ts = cuts r ts + cuts s ts := by
  induction ts generalizing r s with
  | nil => simp
  | cons p ts ih =>
    rw [cuts_cons,cuts_cons r,cuts_cons s,ih (fun us => r (p.1 :: us)) (fun us => s (p.1 :: us))]
    abel

def evalList (r : List X → A) : Raw X →+ A := FreeAbelianGroup.lift r

@[simp] lemma eval_word (r : List X → A) (xs : List X) : evalList r (word xs) = r xs :=
  FreeAbelianGroup.lift_apply_of _ _

lemma eval_comp (f : A →+ B) (r : List X → A) (z : Raw X) :
    f (evalList r z) = evalList (fun xs => f (r xs)) z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change f (evalList r (word xs)) = evalList _ (word xs)
    rw [eval_word,eval_word]
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]

lemma eval_prepend (r : List X → A) (x : X) (z : Raw X) :
    evalList r (prepend x z) = evalList (fun xs => r (x::xs)) z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change evalList r (prepend x (word xs)) = evalList _ (word xs)
    rw [prepend_word,eval_word,eval_word]
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]

lemma eval_cuts_cons (r : List X → List Y → A) (p : X × Y) (z : Raw (X × Y)) :
    evalList (cuts r) (prepend p z) =
      evalList (r [p.1]) (prepend p.2 (reindex Prod.snd z)) +
        evalList (cuts (fun us => r (p.1::us))) z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change evalList (cuts r) (prepend p (word xs)) = _
    rw [prepend_word,eval_word,cuts_cons]
    change _ = evalList _ (prepend p.2 (reindex _ (word xs))) + evalList _ (word xs)
    rw [reindex_word,prepend_word,eval_word,eval_word]
  | neg _ ih => simp only [map_neg,ih]; abel
  | add _ _ ih ik => simp only [map_add,ih,ik]; abel

def deriv (r : List X → List Y → A) (us : List X) (vs : List Y) : A :=
  evalList (fun u => r u vs) (faces us) - sign _ us.length (evalList (r us) (faces vs))

lemma deriv_cons (r : List X → List Y → A) (x : X) (us : List X) (vs : List Y) :
    deriv r (x::us) vs = r us vs - deriv (fun u => r (x::u)) us vs := by
  rw [deriv,deriv,faces_cons,map_sub,eval_word,eval_prepend,List.length_cons,sign_succ]
  abel

lemma deriv_first (r : List X → List Y → A) (x : X) (y : Y) (vs : List Y) :
    deriv r [x] (y::vs) = r [] (y::vs) + r [x] vs - evalList (r [x]) (prepend y (faces vs)) := by
  rw [deriv,faces_cons,faces_nil,map_zero,sub_zero,eval_word,faces_cons,map_sub,eval_word,
    List.length_singleton,sign_succ,sign_zero]
  abel

/-- The two extra terms are exactly the evaluations on the empty
left and empty right faces of the Alexander–Whitney formula. -/
theorem cuts_boundary (r : List X → List Y → A) (ts : List (X × Y)) :
    cuts (deriv r) ts =
      evalList (cuts r) (faces ts) + r [] (ts.map Prod.snd) -
        sign _ ts.length (r (ts.map Prod.fst) []) := by
  induction ts generalizing r with
  | nil => simp
  | cons p ts ih =>
    have e : (fun us => deriv r (p.1::us)) =
        (fun us vs => r us vs - deriv (fun u => r (p.1 :: u)) us vs) :=
      funext (fun us => funext (fun vs => deriv_cons _ _ _ _))
    rw [cuts_cons,deriv_first,e,cuts_sub,ih,faces_cons,map_sub,eval_word,eval_cuts_cons,
      reindex_faces,List.map_cons,List.map_cons,List.length_cons,sign_succ]
    abel

end HaefligerThurston.Tail
