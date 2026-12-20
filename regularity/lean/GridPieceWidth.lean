import GridTrees

/-! Absolute width bounds and control by a finite list of parameter graphs. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}
variable {B : Type} [Fintype B] [Nonempty B]
open scoped Classical
namespace Selectors
variable (s : Selectors Ω B)

def typed (a : List B) (n : ℕ) (l : List (Parameter Ω X)) :=
  s.separated a n l ∧ valid (a.map s.weight) (n+1) l

omit [Fintype B] [Nonempty B] in
lemma typed_step {l : List (Parameter Ω X)} (i : B) {a : List B} (e : s.typed a n l) :
    Built word (s.typed (i::a) n) (2^n) (split (s.weight i) X (word l)) := by
  cases l with
  | nil => have := e.1.1; simp at this
  | cons x xs =>
    have h : xs.length = n := Nat.succ.inj e.1.1
    subst n
    rw [split,AddMonoidHom.comp_apply,divide_cons]
    exact (staircase_count x xs).reindex_word _ (fun _ u =>
      ⟨s.piece u _ e.1,valid_split e.2 u _⟩)

omit [Fintype B] in
theorem typed_grid (a : List B) {l : List X} (e : l.length = n+1) :
    Built word (s.typed a n) (2^(n*a.length)) (mesh Ω X (a.map s.weight) (word l)) := by
  induction a with
  | nil =>
    rw [List.length_nil,mul_zero,pow_zero,List.map_nil,mesh_nil,reindex_word]
    have h : (l.map (constant Ω)).length=n+1 := by rw [List.length_map,e]
    refine .atom ⟨⟨h,s.start _⟩,h,?_⟩
    intro u hu
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
    exact fixed_tree _ _
  | cons i a ih =>
    rw [List.length_cons,Nat.mul_succ,pow_add,List.map_cons,mesh_cons]
    exact ih.substitute _ (fun _ h => s.typed_step i h)

def portion (i : B) (n : ℕ) (l : List (Parameter Ω X)) :=
  s.quiet i l ∧ valid s.weights (n+1) l

def width (B : Type) [Fintype B] (n : ℕ) := 2^(n * (cuts B).length)

lemma at_width (i : B) (c : n < Fintype.card B) :
    Built word (s.portion i n) (width B n) (s.pieceAt i (n+1)) := by
  apply (part_built s.choose i (s.typed_grid (cuts B)
    (show (whole (n+1)).length = n+1 from List.length_ofFn))).enlarge
  rintro l ⟨⟨e,b⟩,rfl⟩
  exact ⟨s.chosen e c,b⟩

omit [Fintype B] [Nonempty B] in
lemma quiet_map {l : List (Parameter Ω X)} {i : B} (h : s.quiet i l)
    (f : X → Y) : s.quiet i (l.map (change Ω f)) := by
  intro u hu v hv x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
  exact congrArg (Bary.map f) (h p hp q hq x hx)

lemma chunk_width (i : B) (c : n < Fintype.card B) {l : List X} (v : l.length=n+1) :
    Built word (s.portion i n) (width B n) ((s.chunk i).op X (word l)) := by
  have e : Built word (s.portion i n) (width B n) (s.pieceAt i l.length) := by
    rw [v];exact s.at_width i c
  change Built _ _ _ (arity _ X _)
  rw [arity_word]
  exact e.reindex_word _ (fun _ h => ⟨s.quiet_map h.1 _,valid_map h.2 _⟩)

end Selectors
end HaefligerThurston.Diagram.Grid
