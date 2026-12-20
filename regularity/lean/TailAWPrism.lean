import TailAW

/-!
# Filtered homotopy for Alexander–Whitney followed by shuffle

Coning at the first vertex gives finite stages P_m. Stage m suffices
for the homotopy equation on tuples of length at most m. Every stage
is natural in both factors and preserves degeneracy and base filtration.
-/

namespace HaefligerThurston.Tail.AW

open Refinement Refinement.Tuples

variable {X Y U V : Type}

def next (P : Raw (X × Y) →+ Raw (X × Y)) : List (X × Y) → Raw (X × Y)
  | [] => 0
  | p::ts => prepend p (word (p::ts) - value (p::ts) - P (faces (p::ts)))

def hom (X Y : Type) : ℕ → Raw (X × Y) →+ Raw (X × Y)
  | 0 => 0
  | n+1 => evalList (next (hom X Y n))

@[simp] lemma hom_zero (z : Raw (X × Y)) : hom X Y 0 z = 0 := rfl

@[simp] lemma hom_nil (X Y : Type) (m : ℕ) : hom X Y m (word []) = 0 := by
  cases m with
  | zero => rfl
  | succ n => rw [hom,eval_word,next]

lemma hom_cons (n : ℕ) (p : X × Y) (ts : List (X × Y)) :
    hom X Y (n+1) (word (p::ts)) =
      prepend p (word (p::ts) - value (p::ts) - hom X Y n (faces (p::ts))) := by
  rw [hom,eval_word,next]

theorem hom_carrier (m : ℕ) (ts : List (X × Y)) :
    hom X Y m (word ts) ∈ words (carrier ts 1) := by
  induction m generalizing ts with
  | zero => simp
  | succ n ih =>
    cases ts with
    | nil => simp
    | cons p ts =>
      rw [hom_cons]
      apply prepend_words (P := carrier (p::ts) 0) (fun _ e => carrier_cone e)
      apply AddSubgroup.sub_mem
      · exact AddSubgroup.sub_mem _ (word_mem ⟨rfl,fun _ => le_rfl⟩) (value_carrier _)
      · apply map_words _ (faces_words _)
        intro us hu
        exact words_mono (fun _ e => carrier_face hu e) (ih us)

theorem hom_degenerate (m : ℕ) {z : Raw (X × Y)} (hz : z ∈ degenerateChains _) :
    hom X Y m z ∈ degenerateChains _ := by
  induction m generalizing z with
  | zero => simp
  | succ n ih =>
    apply map_of_span _ hz
    rintro w ⟨ts,h,rfl⟩
    cases ts with
    | nil => cases h
    | cons p ts =>
      rw [hom_cons]
      exact prepend_degenerate _ (AddSubgroup.sub_mem _
        (AddSubgroup.sub_mem _ (degenerate_word h) (value_degenerate h)) (ih (faces_degenerate h)))

theorem hom_natural (m : ℕ) (f : X → U) (g : Y → V) (z : Raw (X × Y)) :
    reindex (Prod.map f g) (hom X Y m z) = hom U V m (reindex (Prod.map f g) z) := by
  induction m generalizing z with
  | zero => simp
  | succ n ih =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | of ts =>
      change reindex _ (hom X Y (n+1) (word ts)) = hom U V (n+1) (reindex _ (word ts))
      rw [reindex_word]
      cases ts with
      | nil => simp
      | cons p ts =>
        rw [hom_cons,reindex_prepend,map_sub (reindex _),map_sub (reindex _),reindex_word,value_natural,ih,
          reindex_faces,List.map_cons,hom_cons]
    | neg _ ik => simp only [map_neg,ik]
    | add _ _ ik il => simp only [map_add,ik,il]

lemma hom_stable (m : ℕ) {ts : List (X × Y)} (h : ts.length ≤ m) :
    hom X Y (m+1) (word ts) = hom X Y m (word ts) := by
  induction m generalizing ts with
  | zero =>
    have e : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [e,hom_nil,hom_nil]
  | succ n ih =>
    cases ts with
    | nil => rw [hom_nil,hom_nil]
    | cons p ts =>
      rw [hom_cons,hom_cons]
      have e : hom X Y (n+1) (faces (p::ts)) = hom X Y n (faces (p::ts)) := by
        apply eq_of_span _ (faces_words _)
        rintro w ⟨us,hu,rfl⟩
        have l := hu.length
        exact ih (by omega)
      rw [e]

theorem homotopy_raw (m : ℕ) {ts : List (X × Y)} (h : ts.length ≤ m) :
    boundary _ (hom X Y m (word ts)) + hom X Y m (faces ts) = word ts - value ts := by
  induction m generalizing ts with
  | zero =>
    have e : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [e,value]
  | succ n ih =>
    cases ts with
    | nil => simp [value]
    | cons p ts =>
      have st : hom X Y (n+1) (faces (p::ts)) = hom X Y n (faces (p::ts)) := by
        apply eq_of_span _ (faces_words _)
        rintro w ⟨us,hu,rfl⟩
        have l := hu.length
        exact hom_stable n (by omega)
      have t : ((boundary _).comp (hom X Y n) + (hom X Y n).comp (boundary _)) (faces (p::ts))
          = (AddMonoidHom.id (Raw (X × Y)) - rawMap X Y) (faces (p::ts)) := by
        apply eq_of_span _ (faces_words _)
        rintro w ⟨us,hu,rfl⟩
        have l := hu.length
        rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,boundary_word,
          AddMonoidHom.sub_apply,AddMonoidHom.id_apply,raw_word]
        exact ih (by omega)
      rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,boundary_faces,
        map_zero,add_zero,AddMonoidHom.sub_apply,AddMonoidHom.id_apply] at t
      rw [st,hom_cons,boundary_prepend,map_sub (boundary _),map_sub (boundary _),
        boundary_word,boundary_value,t,sub_self,map_zero,sub_zero,sub_add_cancel]

end HaefligerThurston.Tail.AW
