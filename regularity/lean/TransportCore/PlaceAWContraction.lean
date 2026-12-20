import TransportCore.PlaceAWPrimitive
import FiniteDirect.AffinePlotCount

/-!
# Diagonal compared with the shuffle of the two ordered faces

A natural contraction on augmented raw tuple chains cones each remaining
defect at its first vertex. This argument works without identifying any
degenerate simplices with zero.
-/

noncomputable section
namespace FiniteOrderTools.Placement.Linear.Diagonal
open Refinement Refinement.Tuples FreeAbelianGroup
open AffinePlot.Stairs (divide divide_nil divide_cons divide_map divide_boundary
  Built staircase_count StairPath)

variable {X Y : Type} {n : ℕ}

def diag (X : Type) := reindex (fun x : X => (x,x))

def difference (h : Raw X →+ Raw (X × X)) := diag X - divide X - h.comp (boundary X)

lemma difference_apply (h : Raw X →+ Raw (X × X)) (z) :
    difference h z = diag X z - divide X z - h (boundary X z) := rfl

def coneList (h : Raw X →+ Raw (X × X)) : List X → Raw (X × X)
  | [] => 0
  | x::xs => prepend (x,x) (difference h (word (x::xs)))

def trace (X : Type) : ℕ → Raw X →+ Raw (X × X)
  | 0 => 0
  | n+1 => lift (coneList (trace X n))

lemma trace_nil (n : ℕ) : trace X n (word []) = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact lift_apply_of (coneList (trace X n)) []

lemma trace_cons (n : ℕ) (x : X) (xs : List X) :
    trace X (n+1) (word (x::xs)) = prepend (x,x) (difference (trace X n) (word (x::xs))) :=
  lift_apply_of (coneList (trace X n)) (x::xs)

lemma diag_map (f : X → Y) (z : Raw X) :
    reindex (Prod.map f f) (diag X z) = diag Y (reindex f z) := by
  rw [diag,diag,reindex_comp,reindex_comp]
  rfl

lemma trace_map (f : X → Y) (n : ℕ) (z : Raw X) :
    reindex (Prod.map f f) (trace X n z) = trace Y n (reindex f z) := by
  induction n generalizing z with
  | zero => simp [trace]
  | succ n ih =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ e => simp only [map_neg,e]
    | add _ _ e h => simp only [map_add,e,h]
    | of l =>
      change reindex _ (trace _ _ (word l)) = trace _ _ (reindex _ (word l))
      cases l with
      | nil => rw [trace_nil,map_zero,reindex_word,List.map_nil,trace_nil]
      | cons x xs =>
        rw [trace_cons,reindex_prepend,difference_apply,map_sub (reindex _),map_sub (reindex _),
          divide_map,diag_map,ih,reindex_boundary,reindex_word,List.map_cons,trace_cons,difference_apply]
        rfl

lemma diff_d (h : Raw X →+ Raw (X × X)) (l : List X) :
    boundary _ (difference h (word l)) =
      diag X (faces l) - divide X (faces l) - boundary _ (h (faces l)) := by
  rw [difference_apply,map_sub,map_sub,divide_boundary,diag,← reindex_boundary,boundary_word]

lemma trace_d (n : ℕ) (l : List X) (hl : l.length = n+1) :
    boundary _ (trace X (n+1) (word l)) = difference (trace X n) (word l) := by
  induction n generalizing l with
  | zero =>
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hl
    have e : boundary _ (difference (trace X 0) (word [x])) = 0 := by
      rw [diff_d,faces_cons,faces_nil,map_zero,sub_zero,diag,reindex_word,
        List.map_nil,divide_nil,trace_nil,map_zero,sub_self,sub_zero]
    rw [trace_cons,boundary_prepend,e,map_zero,sub_zero]
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons x xs =>
      have e : boundary _ (trace X (n+1) (faces (x::xs))) =
          difference (trace X n) (faces (x::xs)) := by
        apply eq_of_span (f:=(boundary _).comp (trace X (n+1))) (g:=difference (trace X n))
          _ (faces_words _)
        rintro _ ⟨u,hu,rfl⟩
        exact ih u (by have := hu.length;omega)
      have hd : boundary _ (difference (trace X (n+1)) (word (x::xs))) = 0 := by
        rw [diff_d,e,difference_apply,boundary_faces,map_zero,sub_zero,sub_self]
      rw [trace_cons,boundary_prepend,hd,map_zero,sub_zero]

lemma divide_grade {z : Raw X} (h : z ∈ level X n) : divide X z ∈ level (X × X) n := by
  apply map_words _ h
  intro l hl
  cases l with
  | nil => simp at hl
  | cons x xs =>
    rw [divide_cons]
    have le : words (StairPath (x::xs)) ≤ level (X × X) n := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨v,hv,rfl⟩
      exact word_mem (hv.length.trans hl)
    apply le
    have k : ∀ {m : ℕ} {z}, Built word (StairPath (x::xs)) m z → z ∈ words (StairPath (x::xs)) := by
      intro m z he
      induction he with
      | zero => exact AddSubgroup.zero_mem _
      | atom h => exact word_mem h
      | neg _ ih => exact AddSubgroup.neg_mem _ ih
      | add _ _ ih ik => exact AddSubgroup.add_mem _ ih ik
      | le _ _ ih => exact ih
    exact k (staircase_count x xs)

lemma trace_grade {z : Raw X} (h : z ∈ level X n) :
    trace X (n+1) z ∈ level (X × X) (n+1) := by
  induction n generalizing z with
  | zero =>
    apply map_words _ h
    intro l hl
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hl
    rw [trace_cons,difference_apply,trace,AddMonoidHom.zero_apply,sub_zero]
    apply prepend_words (P:=fun l => l.length = 1) (fun _ h => by rw [List.length_cons,h])
    exact AddSubgroup.sub_mem _ (by rw [diag,reindex_word];exact word_mem rfl)
      (divide_grade (word_mem rfl))
  | succ n ih =>
    apply map_words _ h
    intro l hl
    cases l with
    | nil => simp at hl
    | cons x xs =>
      have e : faces (x::xs) ∈ level X n := by
        have le : words (Face (x::xs)) ≤ level X n := by
          apply (AddSubgroup.closure_le _).mpr
          rintro _ ⟨l,hu,rfl⟩
          exact word_mem (show l.length = n+1 by have := hu.length; omega)
        exact le (faces_words _)
      rw [trace_cons,difference_apply,boundary_word]
      have t := ih e
      have d : diag X (word (x::xs)) ∈ level (X × X) (n+1) := by
        rw [diag,reindex_word]
        exact word_mem (by rw [List.length_map,hl])
      apply prepend_words (P:=fun l => l.length = n+2) (fun _ h => by rw [List.length_cons,h])
      exact AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ d (divide_grade (word_mem hl))) t

end FiniteOrderTools.Placement.Linear.Diagonal
