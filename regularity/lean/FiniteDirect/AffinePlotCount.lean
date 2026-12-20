import FiniteDirect.AffinePlotWidth

/-!
# Exact counts for the signed staircase expansion

A shuffle of an i-face and a j-face takes binomial(i+j,j) terms.
Summing over cuts in an ordered p-simplex takes 2^p terms.
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot.Stairs
open Refinement Refinement.Tuples

variable {X Y : Type}

def cost : List X → List Y → ℕ
  | [],_ => 0
  | _::_,[] => 0
  | _::xs,_::ys => Nat.choose (xs.length+ys.length) ys.length

def finalCost : List X → List Y → ℕ
  | [],[] => 1
  | _,_ => 0

lemma cost_cons (x : X) (xs : List X) (y : Y) (ys : List Y) :
    cost (x::xs) (y::ys) = cost xs (y::ys) + cost (x::xs) ys + finalCost xs ys := by
  cases xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons v vs => simp [cost,finalCost]
  | cons u us =>
    cases ys with
    | nil => simp [cost,finalCost]
    | cons v vs =>
      simp only [cost,finalCost,List.length_cons,add_zero]
      rw [← Nat.add_assoc _ vs.length 1,← Nat.succ_eq_add_one,← Nat.succ_eq_add_one vs.length,Nat.choose_succ_succ,show us.length + 1 + vs.length = us.length + vs.length.succ
        by omega,add_comm]

lemma terminal_count (x : X) (xs : List X) (y : Y) (ys : List Y) :
    Built word (Path (x::xs) (y::ys)) (finalCost xs ys)
      (prepend (x,y) (terminal xs ys)) := by
  cases xs <;> cases ys <;> simp only [terminal,finalCost,map_zero,Tuples.prepend_word]
  · exact .atom (.last _ _)
  all_goals exact .zero

theorem shuffle_count (xs : List X) (ys : List Y) :
    Built word (Path xs ys) (cost xs ys) (shuffle xs ys) := by
  match xs,ys with
  | [],ys => rw [shuffle_nil,cost]; exact .zero
  | x::xs,[] => rw [shuffle_nil',cost]; exact .zero
  | x::xs,y::ys =>
    have hl := shuffle_count xs (y::ys)
    have hr := shuffle_count (x::xs) ys
    rw [shuffle_cons,cost_cons,map_add,map_add,sign_natural]
    exact ((hl.prepend_word _ (fun _ p => Path.first _ _ p)).add
      ((hr.prepend_word _ (fun _ p => Path.second _ _ p)).parity _)).add
        (terminal_count _ _ _ _)
termination_by xs.length + ys.length

def StairPath (l : List X) (t : List (X × X)) : Prop :=
  ∃ u x v, l = u ++ x::v ∧ Path (u ++ [x]) (x::v) t

lemma StairPath.length {l : List X} {t : List (X × X)} (h : StairPath l t) :
    t.length = l.length := by
  obtain ⟨u,x,v,rfl,p⟩ := h
  have := p.length
  simp only [List.length_append,List.length_nil,List.length_cons] at *
  omega

lemma snoc_cost (u : List X) (x : X) (l : List X) :
    cost (u ++ [x]) (x::l) = Nat.choose (u.length+l.length) l.length := by
  cases u with
  | nil => rfl
  | cons y ys => simp only [List.cons_append,cost,List.length_append,List.length_nil,
      List.length_cons]

lemma cuts_count (u l : List X) :
    Built word (StairPath (u ++ l)) (∑ i ∈ Finset.range l.length,
      Nat.choose (u.length+l.length-1) i) (cuts u l) := by
  induction l generalizing u with
  | nil => simp only [List.length_nil,Finset.range_zero,Finset.sum_empty,cuts]; exact .zero
  | cons x xs ih =>
    have hh := ih (u ++ [x])
    rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,
      show u.length + 1 + xs.length - 1 = u.length + xs.length by omega] at hh
    have h := (shuffle_count (u ++ [x]) (x::xs)).enlarge
      (Q := StairPath (u ++ x::xs)) (fun _ p => ⟨u,x,xs,rfl,p⟩)
    rw [snoc_cost] at h
    rw [cuts,List.length_cons,Finset.sum_range_succ,add_comm (∑ _ ∈ _,_),show u.length + (xs.length+1) - 1 = u.length+xs.length by omega]
    exact h.add hh

theorem staircase_count (x : X) (xs : List X) :
    Built word (StairPath (x::xs)) (2^xs.length) (cuts [] (x::xs)) := by
  have e := cuts_count [] (x::xs)
  rwa [List.nil_append,List.length_cons,List.length_nil,zero_add,Nat.add_sub_cancel,
    Nat.sum_range_choose] at e

end FiniteOrderTools.AffinePlot.Stairs
