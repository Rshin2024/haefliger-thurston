import GridChunks

/-! Uniformly finite choices of graph parameters at each arity. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}

def trees (X : Type) : List (Weight Ω) → Set (Parameter Ω X)
  | [] => Set.range (constant Ω)
  | w::a => Set.range (constant Ω) ∪ blend w '' ((trees X a) ×ˢ (trees X a))

lemma trees_finite (a : List (Weight Ω)) [Finite X] : (trees X a).Finite := by
  induction a with
  | nil => exact Set.finite_range _
  | cons w a ih => exact (Set.finite_range _).union ((ih.prod ih).image _)

lemma fixed_tree (a : List (Weight Ω)) (x : X) : constant Ω x ∈ trees X a := by
  cases a with
  | nil => exact ⟨x,rfl⟩
  | cons => exact Or.inl ⟨x,rfl⟩

lemma change_tree (a : List (Weight Ω)) (f : X → Y) {u : Parameter Ω X}
    (h : u ∈ trees X a) : change Ω f u ∈ trees Y a := by
  induction a generalizing u with
  | nil =>
    obtain ⟨x,rfl⟩ := h
    exact ⟨f x,rfl⟩
  | cons w a ih =>
    rcases h with ⟨x,rfl⟩|⟨⟨x,y⟩,⟨e,t⟩,rfl⟩
    · exact Or.inl ⟨f x,rfl⟩
    · exact Or.inr ⟨(_, _),⟨ih e,ih t⟩,rfl⟩

def valid (a : List (Weight Ω)) (n : ℕ) (l : List (Parameter Ω X)) :=
  l.length=n ∧ ∀ u ∈ l, u ∈ trees X a

lemma valid_map {a : List (Weight Ω)} {l : List (Parameter Ω X)} (e : valid a n l) (f : X → Y) :
    valid a n (l.map (change Ω f)) := by
  refine ⟨by rw [List.length_map,e.1],?_⟩
  intro u hu
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
  exact change_tree a f (e.2 _ hx)

lemma valid_split {l : List (Parameter Ω X)} {a : List (Weight Ω)}
    (e : valid a n l) {us} (p : StairPath l us) (w : Weight Ω) :
    valid (w::a) n (us.map (blend w)) := by
  refine ⟨by rw [List.length_map,p.length,e.1],?_⟩
  intro u hu
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
  obtain ⟨v,b,t,rfl,h⟩ := p
  obtain ⟨r,s⟩ := h.mem hx
  have d : x.1 ∈ v ++ b::t := by
    simp only [List.mem_append,List.mem_singleton] at r
    simp only [List.mem_append,List.mem_cons]
    exact r.imp_right Or.inl
  exact Or.inr ⟨x,⟨e.2 _ d,e.2 _ (List.mem_append_right _ s)⟩,rfl⟩

end HaefligerThurston.Diagram.Grid
