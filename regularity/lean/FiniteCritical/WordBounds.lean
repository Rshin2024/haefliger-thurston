import FiniteCritical.WordRows

/-!
# Quantitative word lengths for the row correction

The controlling predicate is arbitrary. A signed product of at most L
small letters permits an independent analytic estimate for each entry.
The actor itself never occurs as a separate small letter.
-/

namespace Critical.Word

open scoped commutatorElement

variable {G ι : Type*} [Group G]

/-- A product of at most n signed letters drawn from P. -/
def Short (P : G → Prop) (n : ℕ) (x : G) : Prop :=
  ∃ l : List G, l.length ≤ n ∧ (∀ y ∈ l, P y ∨ P y⁻¹) ∧ l.prod = x

variable {P Q : G → Prop} {m n : ℕ} {x y : G}

theorem Short.one (P : G → Prop) (n : ℕ) : Short P n 1 :=
  ⟨[], Nat.zero_le _, fun _ h => by simp at h, rfl⟩

theorem Short.of (hx : P x) : Short P 1 x := by
  refine ⟨[x], le_rfl, ?_, by simp⟩
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact .inl hx

theorem Short.weaken (hx : Short P n x) (hle : n ≤ m) : Short P m x := by
  obtain ⟨l,hl,hp,rfl⟩ := hx
  exact ⟨l,hl.trans hle,hp,rfl⟩

theorem Short.mono (hx : Short P n x) (hp : ∀ t, P t → Q t) : Short Q n x := by
  obtain ⟨l,hl,hb,rfl⟩ := hx
  exact ⟨l,hl,fun t ht => (hb t ht).imp (hp t) (hp t⁻¹), rfl⟩

theorem Short.mul (hx : Short P n x) (hy : Short P m y) : Short P (n+m) (x*y) := by
  obtain ⟨l,hl,hb,rfl⟩ := hx
  obtain ⟨r,hr,hc,rfl⟩ := hy
  refine ⟨l ++ r, ?_, ?_, List.prod_append⟩
  · rw [List.length_append]
    exact Nat.add_le_add hl hr
  · intro t ht
    exact (List.mem_append.mp ht).elim (hb t) (hc t)

theorem Short.inv (hx : Short P n x) : Short P n x⁻¹ := by
  obtain ⟨l,hl,hb,rfl⟩ := hx
  refine ⟨(l.map fun g => g⁻¹).reverse, ?_, ?_, (List.prod_inv_reverse _).symm⟩
  · simpa only [List.length_reverse, List.length_map]
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
    rw [inv_inv]
    exact (hb u hu).symm

theorem Short.conj (hx : Short P n x) (hy : Short P m y) :
    Short P (n+m+n) (x⁻¹*y*x) := (hx.inv.mul hy).mul hx

theorem Short.prod (l : List G) (h : ∀ t ∈ l, P t) : Short P l.length l.prod :=
  ⟨l,le_rfl,fun t ht => .inl (h t ht), rfl⟩

theorem Short.mem_subgroup (hx : Short P n x) (S : Subgroup G) (h : ∀ t, P t → t ∈ S) :
    x ∈ S := by
  obtain ⟨l,hl,hb,rfl⟩ := hx
  clear hl
  induction l with
  | nil => exact S.one_mem
  | cons g l ih =>
    rw [List.prod_cons]
    refine S.mul_mem ?_ (ih (fun t ht => hb _ (List.mem_cons_of_mem _ ht)))
    rcases hb g List.mem_cons_self with hp | hp
    · exact h _ hp
    · simpa using S.inv_mem (h _ hp)

/-- The four unsigned types of row letters. -/
def Generator (xs : List ι) (A u v : ι → G) (z : G) : Prop :=
  ∃ i ∈ xs, z = u i ∨ z = v i ∨ z = A i*u i*(A i)⁻¹ ∨ z = A i*v i*(A i)⁻¹

theorem bracket_short (a b : G) (h : P b) (k : P (a*b*a⁻¹)) : Short P 2 ⁅a,b⁆ := by
  rw [commutatorElement_def]
  exact (Short.of k).mul (Short.of h).inv

theorem word_short (xs : List ι) (A u : ι → G)
    (h : ∀ i ∈ xs, P (u i) ∧ P (A i*u i*(A i)⁻¹)) :
    Short P (2*xs.length) (word xs A u) := by
  rw [← letters_prod, ← letters_length xs A u]
  refine ⟨_, le_rfl, ?_, rfl⟩
  intro t ht
  obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp ht
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl
  · exact .inl (h i hi).2
  · exact .inr (by simpa only [inv_inv] using (h i hi).1)

theorem combined_short (xs : List ι) (A u v : ι → G)
    (h : ∀ i ∈ xs, P (u i) ∧ P (v i) ∧ P (A i*u i*(A i)⁻¹) ∧ P (A i*v i*(A i)⁻¹)) :
    Short P (4*xs.length) (word xs A (fun i => u i * v i)) := by
  rw [← combined_prod, ← combined_length xs A u v]
  refine ⟨_, le_rfl, ?_, rfl⟩
  intro t ht
  obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp ht
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact .inl (h i hi).2.2.1
  · exact .inl (h i hi).2.2.2
  · exact .inr (by simpa only [inv_inv] using (h i hi).2.1)
  · exact .inr (by simpa only [inv_inv] using (h i hi).1)

/-- A row of m fixed-first brackets costs 2m+1 small-small
brackets, each entry using at most 10m+2 signed letters. -/
theorem errors_bound_of (xs : List ι) (A u v : ι → G) (P : G → Prop)
    (h : ∀ i ∈ xs, P (u i) ∧ P (v i) ∧ P (A i*u i*(A i)⁻¹) ∧ P (A i*v i*(A i)⁻¹)) :
    ∀ p ∈ errors xs A u v,
      Short P (10*xs.length+2) p.1 ∧ Short P (10*xs.length+2) p.2 := by
  induction xs with
  | nil =>
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨Short.one _ _,Short.one _ _⟩
  | cons i xs ih =>
    rw [List.forall_mem_cons] at h
    have C := combined_short xs A u v h.2
    have W := word_short xs A u (fun j hj => ⟨(h.2 j hj).1,(h.2 j hj).2.2.1⟩)
    have T := bracket_short (A i) (v i) h.1.2.1 h.1.2.2.2
    intro p hp
    simp only [errors, List.mem_cons] at hp
    simp only [List.length_cons]
    rcases hp with rfl | rfl | hp
    · exact ⟨(C.conj (Short.of h.1.1)).weaken (by omega), (C.conj T.inv).weaken (by omega)⟩
    · exact ⟨(C.conj T.inv).weaken (by omega), (C.conj W).weaken (by omega)⟩
    · obtain ⟨hl,hr⟩ := ih h.2 p hp
      exact ⟨hl.weaken (by omega), hr.weaken (by omega)⟩

theorem errors_bound (xs : List ι) (A u v : ι → G) :
    ∀ p ∈ errors xs A u v,
      Short (Generator xs A u v) (10*xs.length+2) p.1 ∧
      Short (Generator xs A u v) (10*xs.length+2) p.2 := by
  apply errors_bound_of
  intro i hi
  exact ⟨⟨i,hi,.inl rfl⟩, ⟨i,hi,.inr (.inl rfl)⟩,
    ⟨i,hi,.inr (.inr (.inl rfl))⟩, ⟨i,hi,.inr (.inr (.inr rfl))⟩⟩

end Critical.Word
