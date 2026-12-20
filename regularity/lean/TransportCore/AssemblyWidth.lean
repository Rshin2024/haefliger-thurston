import TransportCore.AssemblySubdivision

/-!
# Polynomial width of coherent ordered subdivision

The count uses signed occurrences before cancellation. Every occurrence
has a derivation by the allowed prisms and faces. The bound is
polynomial in the step count for a fixed length of tuple.
-/

namespace FiniteOrderTools.Assembly.Prism
noncomputable section
open Refinement Refinement.Tuples

variable {X Y : Type}

inductive ListBound (P : List X → Prop) : ℕ → Raw X → Prop
  | empty : ListBound P 0 0
  | one {xs} (h : P xs) : ListBound P 1 (word xs)
  | neg {n z} (h : ListBound P n z) : ListBound P n (-z)
  | add {n m z w} (a : ListBound P n z) (b : ListBound P m w) :
      ListBound P (n+m) (z+w)
  | weaker {n m z} (h : ListBound P n z) (e : n ≤ m) : ListBound P m z

namespace ListBound

variable {P : List X → Prop} {Q : List Y → Prop} {n m : ℕ} {z w : Raw X}

lemma sub (a : ListBound P n z) (b : ListBound P m w) : ListBound P (n+m) (z-w) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

lemma map (h : ListBound P n z) (f : Raw X →+ Raw Y)
    (k : ∀ xs, P xs → ListBound Q m (f (word xs))) : ListBound Q (n*m) (f z) := by
  induction h with
  | empty => rw [map_zero,zero_mul]; exact .empty
  | one hx => rw [one_mul]; exact k _ hx
  | neg _ ih => rw [map_neg]; exact ih.neg
  | add _ _ ix iy => rw [map_add,add_mul]; exact ix.add iy
  | weaker _ e ih => exact ih.weaker (Nat.mul_le_mul_right _ e)

lemma push {Q : List X → Prop} (h : ListBound P n z) {x : X}
    (e : ∀ xs, P xs → Q (x::xs)) : ListBound Q n (prepend x z) := by
  have a : ListBound Q (n*1) (prepend x z) := by
    apply h.map
    intro xs hx
    rw [prepend_word]
    exact .one (e _ hx)
  rwa [mul_one] at a

lemma mono {Q : List X → Prop} (h : ListBound P n z)
    (e : ∀ xs, P xs → Q xs) : ListBound Q n z := by
  have a : ListBound Q (n*1) (AddMonoidHom.id _ z) := h.map _ fun _ k => .one (e _ k)
  rwa [mul_one,AddMonoidHom.id_apply] at a

lemma boundary (xs : List X) : ListBound (Face xs) xs.length (faces xs) := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih =>
    rw [faces_cons,List.length_cons,add_comm]
    exact sub (.one (.drop _ _)) (ih.push (fun _ h => .keep x h))

lemma prism (f g : X → X) (xs : List X) :
    ListBound (Cross f g xs) xs.length (prismRaw f g (word xs)) := by
  rw [prism_word]
  induction xs with
  | nil => exact .empty
  | cons x xs ih =>
    rw [prismWords,map_sub,prepend_word,List.length_cons,add_comm]
    exact sub (.one (.now _ _)) (ih.push (fun _ h => .later x h))

lemma interval (c : X) (f : X → X) (gs : List (X → X)) (xs : List X) :
    ListBound (Trail f gs c xs) (1 + gs.length*xs.length) (cone c f gs (word xs)) := by
  induction gs generalizing f with
  | nil =>
    rw [cone,AddMonoidHom.comp_apply,reindex_word,prepend_word,List.length_nil,zero_mul,add_zero]
    exact .one (.last _ _ _)
  | cons g gs ih =>
    rw [cone,AddMonoidHom.sub_apply,List.length_cons,add_mul,one_mul,← add_assoc]
    exact sub ((ih g).mono (fun _ h => .next f h))
      ((prism f g xs).mono (fun _ h => .this _ _ h))

end ListBound

lemma sublist {xs us : List X} (e : Face xs us) : us.Sublist xs := by
  induction e with
  | drop x xs => exact .cons x (.refl _)
  | keep x _ ih => exact .cons_cons x ih

namespace Plan

variable (D : Plan X Y)

/-- The bound on the number of steps need only hold for faces of this
tuple. The degree bound d stays fixed throughout the recursion. -/
theorem polynomial (xs : List X) (d b : ℕ) (hd : xs.length ≤ d)
    (hb : ∀ x ts, (x::ts).Sublist xs → (D.steps x ts).length ≤ b) :
    ListBound (D.Occurs xs) ((d*(1+b*d))^xs.length) (D.lift (word xs)) := by
  generalize hn : xs.length = n
  induction n using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil =>
      rw [← hn,List.length_nil,pow_zero,lift_nil]
      exact .one .nil
    | cons x ts =>
      have a := hb x ts (.refl _)
      rw [lift_next]
      let K := d*(1+b*d)
      have e : (x::ts).length * (K^ts.length*(1+b*d)) ≤ K^n := by
        apply (Nat.mul_le_mul_right _ hd).trans
        rw [← hn,List.length_cons,pow_succ]
        unfold K
        exact le_of_eq (by ac_rfl)
      refine ListBound.weaker ?_ e
      change ListBound _ _ (((cone (D.center x ts) id (D.steps x ts)).comp D.lift) (faces (x::ts)))
      apply (ListBound.boundary _).map
      intro us h
      have lu : us.length = ts.length := by
        have q := h.length
        simp only [List.length_cons] at q
        omega
      have f := ih ts.length (by simp only [List.length_cons] at hn; omega) us
        ((sublist h).length_le.trans hd) (fun _ _ h' => hb _ _ (h'.trans (sublist h))) lu
      rw [AddMonoidHom.comp_apply]
      apply f.map
      intro ys hy
      apply ((ListBound.interval _ _ _ _).mono (fun _ p => Occurs.via h hy p)).weaker
      exact Nat.add_le_add_left (Nat.mul_le_mul a (hy.length.le.trans
        ((sublist h).length_le.trans hd))) _

end Plan
end
end FiniteOrderTools.Assembly.Prism
