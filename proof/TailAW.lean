import TailCuts

/-!
# The Alexander–Whitney map followed by the signed shuffle

We work first on the raw augmented complex. The map on the empty word
is the identity. Its boundary contribution matters in degree zero.
The carrier estimate includes an arbitrary preceding vertex for coning.
-/

namespace HaefligerThurston.Tail

open Refinement Refinement.Tuples

variable {X Y U V A : Type} [AddCommGroup A]

lemma eval_self (f : Raw X →+ A) (z : Raw X) :
    evalList (fun xs => f (word xs)) z = f z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs => exact eval_word _ xs
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]

lemma words_mono {P S : List X → Prop} (e : ∀ xs, P xs → S xs) : words P ≤ words S := by
  apply (AddSubgroup.closure_le _).mpr
  rintro v ⟨xs,h,rfl⟩
  exact word_mem (e _ h)

def carrier (ts : List (X × Y)) (k : ℕ) (us : List (X × Y)) : Prop :=
  us.length = ts.length + k ∧ ∀ p, steps Prod.snd (p::us) ≤ steps Prod.snd (p::ts)

lemma carrier_base {ts us : List (X × Y)} {k : ℕ} (h : carrier ts k us) :
    steps Prod.snd us ≤ steps Prod.snd ts := by
  cases ts with
  | nil =>
    cases us with
    | nil => exact le_rfl
    | cons p us =>
      have e := h.2 p
      rw [steps_cons,jump_same,zero_add] at e
      exact e
  | cons p ts =>
    have e := h.2 p
    rw [steps_cons Prod.snd p p,jump_same,zero_add] at e
    exact le_trans (steps_face Prod.snd (Face.drop p us)).1 e

lemma carrier_cone {p : X × Y} {ts us : List (X × Y)}
    (h : carrier (p::ts) 0 us) : carrier (p::ts) 1 (p::us) := by
  refine ⟨by rw [List.length_cons,h.1,add_zero],fun w => ?_⟩
  have e := h.2 p
  rw [steps_cons Prod.snd p p,jump_same,zero_add] at e
  rw [steps_cons,steps_cons Prod.snd w p]
  exact Nat.add_le_add_left e _

lemma carrier_face {ts us vs : List (X × Y)} (h : Face ts us) (e : carrier us 1 vs) :
    carrier ts 0 vs :=
  ⟨by rw [e.1,h.length,add_zero],fun p => le_trans (e.2 p) ((steps_face Prod.snd h).2 p)⟩

lemma steps_shuffle_prefix {xs : List X} {ys : List Y} {us : List (X × Y)}
    (h : Path xs ys us) (p : X × Y) :
    steps Prod.snd (p::us) = steps id (p.2::ys) := by
  have e : steps Prod.snd us = steps id ys := steps_shuffle id h
  cases h <;> rw [steps_cons,steps_cons id,e] <;> rfl

lemma carrier_shuffle {ts : List (X × Y)} {xs : List X} {ys : List Y}
    (c : Cut ts xs ys) : shuffle xs ys ∈ words (carrier ts 0) := by
  refine words_mono ?_ (shuffle_words xs ys)
  intro us h
  have e := h.length
  have l := c.length
  refine ⟨by omega,fun p => ?_⟩
  rw [steps_shuffle_prefix h]
  exact c.steps_prefix p

namespace AW

def value : List (X × Y) → Raw (X × Y)
  | [] => word []
  | p::ts => cuts shuffle (p::ts)

def rawMap (X Y : Type) : Raw (X × Y) →+ Raw (X × Y) := evalList value

@[simp] lemma raw_word (ts : List (X × Y)) : rawMap X Y (word ts) = value ts := eval_word _ _

lemma value_ne {ts : List (X × Y)} (h : ts ≠ []) : value ts = cuts shuffle ts := by
  cases ts with
  | nil => contradiction
  | cons => rfl

lemma value_carrier (ts : List (X × Y)) : value ts ∈ words (carrier ts 0) := by
  cases ts with
  | nil => exact word_mem ⟨rfl,fun _ => le_rfl⟩
  | cons p ts =>
    rw [value]
    exact cuts_mem (fun _ _ c => carrier_shuffle c)

lemma value_degenerate {ts : List (X × Y)} (h : Degenerate ts) :
    value ts ∈ degenerateChains (X × Y) := by
  rw [value_ne h.ne_nil]
  apply cuts_mem
  intro xs ys c
  rcases c.degenerate h with e|e
  · exact shuffle_degenerate_left e ys
  · exact shuffle_degenerate_right xs e

lemma value_natural (f : X → U) (g : Y → V) (ts : List (X × Y)) :
    reindex (Prod.map f g) (value ts) = value (ts.map (Prod.map f g)) := by
  cases ts with
  | nil => rw [value,reindex_word]; rfl
  | cons p ts =>
    rw [value,value_ne (by simp),cuts_map,cuts_reindex]
    exact cuts_congr (fun _ _ _ => reindex_shuffle f g _ _)

lemma natural (f : X → U) (g : Y → V) (z : Raw (X × Y)) :
    reindex (Prod.map f g) (rawMap X Y z) =
      rawMap U V (reindex (Prod.map f g) z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of ts =>
    change reindex _ (rawMap X Y (word ts)) = rawMap U V (reindex _ (word ts))
    rw [raw_word,reindex_word,raw_word,value_natural]
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]

lemma deriv_shuffle (us : List X) (vs : List Y) :
    deriv shuffle us vs = boundary _ (shuffle us vs) - exceptional us vs := by
  rw [deriv,shuffle_boundary,degree_sign]
  change left vs (faces us) - sign _ us.length (rightFactor us (faces vs)) = _
  abel

lemma exceptional_vanish {ts : List (X × Y)} (l : 2 ≤ ts.length) :
    cuts (fun xs ys => (exceptional xs ys : Raw (X × Y))) ts = 0 := by
  apply cuts_zero
  intro xs ys c
  have len := c.length
  match xs,ys with
  | [],_ => rfl
  | _::_,[] => rfl
  | _::u::us,_::_ => rfl
  | [_],_::v::vs => rfl
  | [_],[_] =>
    simp only [List.length_cons,List.length_nil] at len
    omega

lemma boundary_long {ts : List (X × Y)} (l : 2 ≤ ts.length) :
    boundary _ (value ts) = rawMap X Y (faces ts) := by
  have h := cuts_boundary (shuffle (X := X) (Y := Y)) ts
  have e : deriv (shuffle (X := X) (Y := Y)) =
      (fun us vs => boundary _ (shuffle us vs) - exceptional us vs) :=
    funext (fun _ => funext (fun _ => deriv_shuffle _ _))
  rw [e,cuts_sub,exceptional_vanish l,sub_zero,shuffle_nil,shuffle_nil',map_zero,
    add_zero,sub_zero] at h
  rw [value_ne (by rintro rfl; contradiction),cuts_map,h]
  apply eq_of_span _ (faces_words ts)
  rintro v ⟨us,hu,rfl⟩
  rw [eval_word,raw_word,value_ne]
  intro hempty
  have e' := hu.length
  rw [hempty,List.length_nil] at e'
  omega

theorem boundary_value (ts : List (X × Y)) : boundary _ (value ts) = rawMap X Y (faces ts) := by
  match ts with
  | [] => simp [value]
  | [p] =>
    rw [value,cuts_cons,cuts_nil,add_zero,List.map_nil,shuffle_point,List.map_cons,List.map_nil,boundary_word,
      faces_cons,faces_nil,map_zero,sub_zero,raw_word]
    rfl
  | _::_::_ => exact boundary_long (by simp)

theorem chain (z : Raw (X × Y)) :
    boundary _ (rawMap X Y z) = rawMap X Y (boundary _ z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of ts =>
    change boundary _ (rawMap X Y (word ts)) = rawMap X Y (boundary _ (word ts))
    rw [raw_word,boundary_word,boundary_value]
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]

end AW

end HaefligerThurston.Tail
