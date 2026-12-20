import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Ordered commutator words and admissibility

All products use the order of the list, with no commutativity hypothesis.
A fixed list of actors can be reused in a family. The predicate on moving
entries can include both support and quantitative size conditions.
-/

namespace Critical.Word

open scoped commutatorElement

variable {G ι : Type*} [Group G]

/-- Evaluate an ordered list of commutator pairs. -/
def eval (ps : List (G × G)) : G := (ps.map fun p => ⁅p.1,p.2⁆).prod

/-- A list-indexed product with fixed first entries. -/
def word (xs : List ι) (A u : ι → G) : G := (xs.map fun i => ⁅A i,u i⁆).prod

@[simp] theorem eval_nil : eval ([] : List (G × G)) = 1 := rfl

@[simp] theorem eval_cons (p : G × G) (ps : List (G × G)) :
    eval (p :: ps) = ⁅p.1,p.2⁆ * eval ps := rfl

@[simp] theorem eval_append (ps qs : List (G × G)) :
    eval (ps ++ qs) = eval ps * eval qs := by
  simp only [eval, List.map_append, List.prod_append]

@[simp] theorem word_nil (A u : ι → G) : word [] A u = 1 := rfl

@[simp] theorem word_cons (i : ι) (xs : List ι) (A u : ι → G) :
    word (i :: xs) A u = ⁅A i,u i⁆ * word xs A u := rfl

@[simp] theorem word_append (xs ys : List ι) (A u : ι → G) :
    word (xs ++ ys) A u = word xs A u * word ys A u := by
  simp only [word, List.map_append, List.prod_append]

theorem eval_map (xs : List ι) (A u : ι → G) :
    eval (xs.map fun i => (A i,u i)) = word xs A u := by
  simp only [eval, word, List.map_map, Function.comp_def]

/-- Small-small, fixed-small, and small-fixed entries respectively. -/
def Entry (P : G → Prop) (F : List G) (x y : G) : Prop :=
  (P x ∧ P y) ∨ (x ∈ F ∧ P y) ∨ (P x ∧ y ∈ F)

def Admissible (P : G → Prop) (F : List G) (ps : List (G × G)) : Prop :=
  ∀ p ∈ ps, Entry P F p.1 p.2

/-- A word of length at most n with the indicated control of its entries. -/
def Rep (P : G → Prop) (F : List G) (n : ℕ) (z : G) : Prop :=
  ∃ ps : List (G × G), ps.length ≤ n ∧ Admissible P F ps ∧ eval ps = z

variable {P Q : G → Prop} {F D : List G} {ps qs : List (G × G)} {n m : ℕ} {z w : G}

omit [Group G] in
theorem Entry.mono {x y : G} (h : Entry P F x y)
    (hp : ∀ t, P t → Q t) (hf : F ⊆ D) : Entry Q D x y := by
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact .inl ⟨hp _ hx, hp _ hy⟩
  · exact .inr (.inl ⟨hf hx, hp _ hy⟩)
  · exact .inr (.inr ⟨hp _ hx, hf hy⟩)

omit [Group G] in
theorem Admissible.mono (h : Admissible P F ps)
    (hp : ∀ t, P t → Q t) (hf : F ⊆ D) : Admissible Q D ps :=
  fun p hmem => (h p hmem).mono hp hf

omit [Group G] in
theorem Admissible.append (h : Admissible P F ps) (k : Admissible P F qs) :
    Admissible P F (ps ++ qs) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (h p) (k p)

theorem Rep.mono (h : Rep P F n z)
    (hp : ∀ t, P t → Q t) (hf : F ⊆ D) (hn : n ≤ m) : Rep Q D m z := by
  obtain ⟨l,hl,ha,he⟩ := h
  exact ⟨l, hl.trans hn, ha.mono hp hf, he⟩

theorem Rep.mul (h : Rep P F n z) (k : Rep P F m w) : Rep P F (n+m) (z*w) := by
  obtain ⟨l,hl,ha,rfl⟩ := h
  obtain ⟨r,hr,hb,rfl⟩ := k
  refine ⟨l ++ r, ?_, ha.append hb, eval_append _ _⟩
  rw [List.length_append]
  exact Nat.add_le_add hl hr

theorem Rep.mul_append (h : Rep P F n z) (k : Rep P D m w) :
    Rep P (F ++ D) (n+m) (z*w) :=
  (h.mono (fun _ t => t) (fun _ a => List.mem_append_left _ a) le_rfl).mul
    (k.mono (fun _ t => t) (fun _ a => List.mem_append_right _ a) le_rfl)

theorem rep_one (P : G → Prop) (F : List G) (n : ℕ) : Rep P F n 1 :=
  ⟨[], Nat.zero_le n, fun _ h => by simp at h, rfl⟩

theorem Entry.rep {x y : G} (h : Entry P F x y) : Rep P F 1 ⁅x,y⁆ := by
  refine ⟨[(x,y)], le_rfl, ?_, ?_⟩
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact h
  · simp

theorem word_rep (xs : List ι) (A u : ι → G) (P : G → Prop)
    (h : ∀ i ∈ xs, P (u i)) : Rep P (xs.map A) xs.length (word xs A u) := by
  refine ⟨xs.map fun i => (A i,u i), ?_, ?_, eval_map _ _ _⟩
  · simp
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact .inr (.inl ⟨List.mem_map.mpr ⟨i,hi,rfl⟩, h i hi⟩)

/-- The fixed-second conversion in (22). -/
theorem fixed_second (z A : G) : ⁅z,A⁆ = ⁅A⁻¹,A*z*A⁻¹⁆ := by
  simp [commutatorElement_def, mul_assoc]

theorem right_mul_commute (x y z : G) (h : Commute y z) : ⁅x*y,z⁆ = ⁅x,z⁆ := by
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_assoc x y z, h.eq]
  simp [mul_assoc]

theorem displaced (x y A : G) (h : Commute (A*x⁻¹*A⁻¹) y) :
    ⁅x,y⁆ = ⁅⁅x,A⁆,y⁆ := by
  rw [commutatorElement_def x A, show x*A*x⁻¹*A⁻¹ = x*(A*x⁻¹*A⁻¹) by simp only [mul_assoc]]
  exact (right_mul_commute x _ y h).symm

/-- A displacer converts a small-small bracket to three mixed brackets. -/
theorem small_fixed (x y A : G) (h : Commute (A*x⁻¹*A⁻¹) y) :
    ⁅x,y⁆ = ⁅x,A⁆ * ⁅y,A⁆ * ⁅A,y*x⁆ := by
  rw [displaced x y A h]
  simp [commutatorElement_def, mul_assoc]

theorem small_fixed_first (x y A : G) (h : Commute (A*x⁻¹*A⁻¹) y) :
    ⁅x,y⁆ = ⁅A⁻¹,A*x*A⁻¹⁆ * ⁅A⁻¹,A*y*A⁻¹⁆ * ⁅A,y*x⁆ := by
  rw [small_fixed x y A h, fixed_second x A, fixed_second y A]

end Critical.Word
