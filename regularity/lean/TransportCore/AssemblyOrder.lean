import TransportCore.AssemblyWidth

/-!
# Support of a prism plan

The reflexive comparisons are included explicitly. They are required
at the doubled vertex, where both the old and new images occur.
-/

namespace FiniteOrderTools.Assembly.Prism

variable {X : Type} {f g : X → X} {xs ys : List X}
  {R Q : X → X → Prop}

structure Ordered (R : X → X → Prop) (xs : List X) : Prop where
  same : ∀ x ∈ xs, R x x
  pairs : List.Pairwise R xs

namespace Ordered

lemma mono (h : Ordered R xs) (e : ∀ x y, R x y → Q x y) : Ordered Q xs :=
  ⟨fun _ hi => e _ _ (h.same _ hi),h.pairs.imp fun a => e _ _ a⟩

lemma cons {x : X} (a : R x x) (b : ∀ y ∈ xs, R x y) (h : Ordered R xs) :
    Ordered R (x::xs) := by
  constructor
  · intro y hy
    rcases List.mem_cons.mp hy with rfl|u
    · exact a
    · exact h.same _ u
  · exact List.pairwise_cons.mpr ⟨b,h.pairs⟩

lemma tail {x : X} (h : Ordered R (x::xs)) : Ordered R xs :=
  ⟨fun _ u => h.same _ (List.mem_cons_of_mem _ u),(List.pairwise_cons.mp h.pairs).2⟩

lemma change (f : X → X) (h : Ordered R xs) (e : ∀ x y, R x y → Q (f x) (f y)) :
    Ordered Q (xs.map f) := by
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact e _ _ (h.same _ hx)
  · exact List.pairwise_map.mpr (h.pairs.imp (fun a => e _ _ a))

end Ordered

structure Link (R Q : X → X → Prop) (f g : X → X) : Prop where
  left : ∀ u v, R u v → Q (f u) (f v)
  right : ∀ u v, R u v → Q (g u) (g v)
  mixed : ∀ u v, R u v → Q (f u) (g v)

lemma Cross.source (h : Cross f g xs ys) {y : X} (hy : y ∈ ys) :
    ∃ x ∈ xs, y = f x ∨ y = g x := by
  induction h with
  | now x xs =>
    rcases List.mem_cons.mp hy with e|e
    · exact ⟨x,List.mem_cons_self,.inl e⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp e
    exact ⟨u,hu,.inr rfl⟩
  | later x _ ih =>
    rcases List.mem_cons.mp hy with e|e
    · exact ⟨x,List.mem_cons_self,.inl e⟩
    obtain ⟨u,hu,p⟩ := ih e
    exact ⟨u,List.mem_cons_of_mem _ hu,p⟩

theorem Cross.ordered (h : Cross f g xs ys) (a : Ordered R xs) (b : Link R Q f g) :
    Ordered Q ys := by
  induction h with
  | now x xs =>
    have r := a.same x List.mem_cons_self
    refine Ordered.cons (b.left _ _ r) ?_ (a.change g b.right)
    intro y hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    apply b.mixed
    rcases List.mem_cons.mp hv with rfl|hv
    · exact r
    · exact (List.pairwise_cons.mp a.pairs).1 _ hv
  | later x h ih =>
    refine Ordered.cons (b.left _ _ (a.same x List.mem_cons_self)) ?_ (ih a.tail)
    intro y hy
    obtain ⟨v,hv,e⟩ := h.source hy
    have r := (List.pairwise_cons.mp a.pairs).1 v hv
    rcases e with rfl|rfl
    · exact b.left _ _ r
    · exact b.mixed _ _ r

/-- A final constant map allows coning to the terminal vertex. -/
inductive Program (R Q : X → X → Prop) (c : X) :
    (X → X) → List (X → X) → Prop
  | endAt (h : Q c c) : Program R Q c (fun _ => c) []
  | step {f g gs} (a : Link R Q f g) (b : Program R Q c g gs) : Program R Q c f (g::gs)

theorem Trail.ordered {gs c} (h : Trail f gs c xs ys) (a : Ordered R xs)
    (p : Program R Q c f gs) : Ordered Q ys := by
  induction h with
  | last =>
    cases p with
    | endAt h =>
      refine Ordered.cons h ?_ (a.change _ (fun _ _ _ => h))
      intro y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact h
  | this _ _ h =>
    cases p with
    | step l _ => exact h.ordered a l
  | next _ _ ih =>
    cases p with
    | step _ t => exact ih a t

end FiniteOrderTools.Assembly.Prism
