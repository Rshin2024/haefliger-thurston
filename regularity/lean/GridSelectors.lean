import GridMesh
import Mathlib.Data.List.Chain

/-! Binary selection of a cut. At the new collar the second graph
is read. Every earlier collar reads only the first graph. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}
variable {B : Type} [Nonempty B]

structure Selectors (Ω B : Type) where
  region : B → Set Ω
  weight : B → Weight Ω
  high : ∀ i, ∀ x ∈ region i, (weight i x).val = 1
  low : ∀ i j, j ≠ i → ∀ x ∈ region j, (weight i x).val = 0

namespace Selectors
variable (s : Selectors Ω B)

def one (a : List B) (u v : Parameter Ω X) :=
  ∃ i : B, ∀ j ∈ a, j ≠ i → ∀ x ∈ s.region j, u x = v x

omit [Nonempty B] in
lemma first {a : List B} {x y : Parameter Ω X} (e : s.one a x y)
    (i : B) (z : Parameter Ω X) :
    s.one (i::a) (blend (s.weight i) (x,z)) (blend (s.weight i) (y,z)) := by
  obtain ⟨k,h⟩ := e
  refine ⟨k,?_⟩
  intro j hj u w hw
  unfold blend
  by_cases t : j=i
  · subst j;rw [Bary.right (s.high i _ hw),Bary.right (s.high i _ hw)]
  rw [Bary.left (s.low i j t _ hw),Bary.left (s.low i j t _ hw)]
  exact h _ ((List.mem_cons.mp hj).resolve_left t) u w hw

omit [Nonempty B] in
lemma second (a : List B) (i : B) (x y z : Parameter Ω X) :
    s.one (i::a) (blend (s.weight i) (z,x)) (blend (s.weight i) (z,y)) := by
  refine ⟨i,?_⟩
  intro j _ t w hw
  unfold blend
  rw [Bary.left (s.low i j t _ hw),Bary.left (s.low i j t _ hw)]

omit [Nonempty B] in
lemma path {xs ys : List (Parameter Ω X)} {us}
    (h : Tuples.Path xs ys us) (i : B) {a : List B} (e : xs.IsChain (s.one a)) :
    (us.map (blend (s.weight i))).IsChain (s.one (i::a)) := by
  induction h with
  | last => exact .singleton _
  | @first x y xs ys us h ih =>
    cases xs with
    | nil => cases h
    | cons z zs =>
      obtain ⟨v,rfl⟩ := h.start
      obtain ⟨ha,hb⟩ := List.isChain_cons_cons.mp e
      exact List.isChain_cons_cons.mpr ⟨s.first ha i y,ih hb⟩
  | @second x y xs ys us h ih =>
    cases ys with
    | nil => cases h
    | cons z zs =>
      obtain ⟨v,rfl⟩ := h.start
      exact List.isChain_cons_cons.mpr ⟨s.second _ _ _ _ _,ih e⟩

def separated (a : List B) (n : ℕ) (v : List (Parameter Ω X)) :=
  v.length = n+1 ∧ v.IsChain (s.one a)

omit [Nonempty B] in
lemma piece {l : List (Parameter Ω X)} {us} (h : StairPath l us) (i : B)
    {a : List B} (e : s.separated a n l) :
    s.separated (i::a) n (us.map (blend (s.weight i))) := by
  refine ⟨by rw [List.length_map,h.length,e.1],?_⟩
  obtain ⟨u,x,v,rfl,hp⟩ := h
  exact s.path hp _ (List.isChain_split.mp e.2).1

omit [Nonempty B] in
lemma step {l : List (Parameter Ω X)} (i : B) {a : List B} (e : s.separated a n l) :
    Built word (s.separated (i::a) n) (2^n) (split (s.weight i) X (word l)) := by
  cases l with
  | nil => have := e.1; simp at this
  | cons x xs =>
    have h : xs.length = n := Nat.succ.inj e.1
    rw [split,AddMonoidHom.comp_apply,divide_cons,←h]
    exact (staircase_count x xs).reindex_word _ (fun _ u => s.piece u _ (h.symm ▸ e))

lemma start (l : List (Parameter Ω X)) : l.IsChain (s.one []) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    cases l with
    | nil => exact .singleton _
    | cons y l => exact List.isChain_cons_cons.mpr ⟨⟨Classical.arbitrary _,by simp⟩,ih⟩

theorem grid (a : List B) {l : List X} (e : l.length = n+1) :
    Built word (s.separated a n) (2^(n*a.length)) (mesh Ω X (a.map s.weight) (word l)) := by
  induction a with
  | nil =>
    rw [List.length_nil,mul_zero,pow_zero,List.map_nil,mesh_nil,reindex_word]
    exact .atom ⟨by rw [List.length_map,e],s.start _⟩
  | cons i a ih =>
    rw [List.length_cons,Nat.mul_succ,pow_add,List.map_cons,mesh_cons]
    exact ih.substitute _ (fun _ h => s.step i h)

end Selectors
end HaefligerThurston.Diagram.Grid
