import FiniteCritical.WordCore
import Mathlib.Data.List.FinRange

/-!
# Fixed first entries, independent of the chosen witness

One block is reserved per possible factor. An input has only an upper
bound on the number of brackets and can use either coordinate for a
fixed entry. Every unused slot is filled by an identity moving entry.
-/

namespace Critical.Word

open scoped commutatorElement

variable {G κ : Type*} [Group G]

/-- The first entries are exactly F, including repetitions. -/
def Fixed (P : G → Prop) (F : List G) (z : G) : Prop :=
  ∃ ps : List (G × G), ps.map Prod.fst = F ∧ (∀ p ∈ ps, P p.2) ∧ eval ps = z

variable {P Q : G → Prop} {F D : List G} {x y z w A : G} {n : ℕ}

theorem Fixed.one (F : List G) (h : P 1) : Fixed P F 1 := by
  refine ⟨F.map (fun a => (a,1)), ?_, ?_, ?_⟩
  · simp [Function.comp_def]
  · intro p hp
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    exact h
  · induction F with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, eval_cons, ih]
      simp

theorem Fixed.single (x : G) (hy : P y) : Fixed P [x] ⁅x,y⁆ := by
  refine ⟨[(x,y)], rfl, ?_, by simp⟩
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact hy

theorem Fixed.append (h : Fixed P F z) (k : Fixed P D w) :
    Fixed P (F ++ D) (z*w) := by
  obtain ⟨l,rfl,hl,rfl⟩ := h
  obtain ⟨r,rfl,hr,rfl⟩ := k
  exact ⟨l ++ r,List.map_append,fun t ht => (List.mem_append.mp ht).elim (hl t) (hr t),
    eval_append _ _⟩

theorem Fixed.padLeft (h : Fixed P F z) (D : List G) (h1 : P 1) :
    Fixed P (D ++ F) z := by
  simpa only [one_mul] using (Fixed.one D h1).append h

theorem Fixed.padRight (h : Fixed P F z) (D : List G) (h1 : P 1) :
    Fixed P (F ++ D) z := by
  simpa only [mul_one] using h.append (Fixed.one D h1)

theorem Fixed.of_mem (h1 : P 1) (hx : x ∈ F) (hy : P y) : Fixed P F ⁅x,y⁆ := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
  exact ((Fixed.single _ hy).padRight r h1).padLeft l h1

theorem Fixed.mono (h : Fixed P F z) (hq : ∀ t, P t → Q t) : Fixed Q F z := by
  obtain ⟨l,rfl,hl,rfl⟩ := h
  exact ⟨l,rfl,fun p hp => hq _ (hl p hp),rfl⟩

/-- Convert an arbitrary list of pairs into one explicit finite index type. -/
theorem eval_eq_word (ps : List (G × G)) :
    eval ps = word (List.finRange ps.length) (fun i => (ps.get i).1) (fun i => (ps.get i).2) := by
  rw [← eval_map]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp [List.get_eq_getElem]

theorem Fixed.toWord (h : Fixed P F z) :
    ∃ b : Fin F.length → G, (∀ i, P (b i)) ∧ word (List.finRange F.length) F.get b = z := by
  obtain ⟨l,rfl,hl,rfl⟩ := h
  let b (i : Fin (l.map Prod.fst).length) :=
    (l[i.val]'(by simpa only [List.length_map] using i.isLt)).2
  refine ⟨b, fun i => hl _ (List.getElem_mem _), ?_⟩
  rw [← eval_map]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp [List.get_eq_getElem,b]

/-- Reserve space for one displaced pair, one fixed first entry and
one fixed second entry. Exactly one of these three parts is ever needed. -/
def block (A : G) (F : List G) : List G := [A⁻¹,A⁻¹,A] ++ F ++ F.map (·⁻¹)

def actors (A : G) (F : List G) : ℕ → List G
  | 0 => []
  | m+1 => block A F ++ actors A F m

theorem actors_length (A : G) (F : List G) (n : ℕ) :
    (actors A F n).length = n * (3 + 2 * F.length) := by
  induction n with
  | zero => simp [actors]
  | succ n ih =>
    simp only [actors, block, List.length_append, List.length_map, List.length_cons,
      List.length_nil, ih, Nat.succ_mul]
    omega

theorem actors_mem (hx : x ∈ actors A F n) : x ∈ A :: F ∨ x⁻¹ ∈ A :: F := by
  induction n with
  | zero => simp [actors] at hx
  | succ n ih =>
    rw [actors, List.mem_append] at hx
    rcases hx with h | h
    · simp only [block, List.mem_append, List.mem_cons, List.mem_nil_iff,
        or_false, List.mem_map] at h
      rcases h with ((rfl | rfl | rfl) | hf) | ⟨t,ht,rfl⟩
      · simp
      · simp
      · simp
      · exact .inl (List.mem_cons_of_mem _ hf)
      · exact .inr (by simpa using List.mem_cons_of_mem A ht)
    · exact ih h

/-- All possible moving entries after conversion. -/
def Moving (P : G → Prop) (A : G) (F : List G) (t : G) : Prop :=
  t = 1 ∨ P t ∨ (∃ b c, P b ∧ P c ∧ t = b*c) ∨
    ∃ a ∈ A :: F, ∃ b, P b ∧ t = a*b*a⁻¹

theorem Moving.one (P : G → Prop) (A : G) (F : List G) : Moving P A F 1 := .inl rfl

theorem Moving.of (h : P x) : Moving P A F x := .inr (.inl h)

theorem Moving.mul (hx : P x) (hy : P y) : Moving P A F (x*y) :=
  .inr (.inr (.inl ⟨x,y,hx,hy,rfl⟩))

theorem Moving.conj (ha : z ∈ A :: F) (hx : P x) : Moving P A F (z*x*z⁻¹) :=
  .inr (.inr (.inr ⟨z,ha,x,hx,rfl⟩))

theorem Entry.fixed (h : Entry P F x y) (A : G)
    (disp : ∀ b c, P b → P c → Commute (A*b⁻¹*A⁻¹) c) :
    Fixed (Moving P A F) (block A F) ⁅x,y⁆ := by
  have h1 := Moving.one P A F
  unfold block
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [small_fixed_first x y A (disp _ _ hx hy)]
    have ax := Fixed.single A⁻¹ (Moving.conj (F := F) (List.mem_cons_self (a := A)) hx)
    have ay := Fixed.single A⁻¹ (Moving.conj (F := F) (List.mem_cons_self (a := A)) hy)
    have yx := Fixed.single A (Moving.mul (A := A) (F := F) hy hx)
    exact (((ax.append ay).append yx).padRight F h1).padRight _ h1
  · exact ((Fixed.of_mem h1 hx (Moving.of hy)).padLeft _ h1).padRight _ h1
  · rw [fixed_second x y]
    exact (Fixed.of_mem h1 (List.mem_map.mpr ⟨y,hy,rfl⟩)
      (Moving.conj (List.mem_cons_of_mem _ hy) hx)).padLeft _ h1

theorem Admissible.fixed {ps : List (G × G)} (h : Admissible P F ps)
    (hlen : ps.length ≤ n) (A : G)
    (disp : ∀ b c, P b → P c → Commute (A*b⁻¹*A⁻¹) c) :
    Fixed (Moving P A F) (actors A F n) (eval ps) := by
  induction n generalizing ps with
  | zero =>
    have hn : ps = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    rw [hn,eval_nil]
    exact Fixed.one _ (Moving.one P A F)
  | succ n ih =>
    cases ps with
    | nil => exact Fixed.one _ (Moving.one P A F)
    | cons p ps =>
      rw [actors,eval_cons]
      exact ((h p List.mem_cons_self).fixed A disp).append (ih
        (fun t ht => h t (List.mem_cons_of_mem _ ht)) (Nat.le_of_succ_le_succ hlen))

theorem Rep.fixed (h : Rep P F n z) (A : G)
    (disp : ∀ b c, P b → P c → Commute (A*b⁻¹*A⁻¹) c) :
    Fixed (Moving P A F) (actors A F n) z := by
  obtain ⟨ps,hlen,hp,rfl⟩ := h
  exact hp.fixed hlen A disp

theorem Rep.fixedWord (h : Rep P F n z) (A : G)
    (disp : ∀ b c, P b → P c → Commute (A*b⁻¹*A⁻¹) c) :
    ∃ b : Fin (actors A F n).length → G, (∀ i, Moving P A F (b i)) ∧
      word (List.finRange (actors A F n).length) (actors A F n).get b = z :=
  (h.fixed A disp).toWord

/-- The same first entries and the same order work for every row. -/
theorem fixedRows (A : G) (F : List G) (n : ℕ) (P : κ → G → Prop) (z : κ → G)
    (h : ∀ k, Rep (P k) F n (z k))
    (disp : ∀ k b c, P k b → P k c → Commute (A*b⁻¹*A⁻¹) c) :
    ∃ b : κ → Fin (actors A F n).length → G,
      (∀ k i, Moving (P k) A F (b k i)) ∧
      ∀ k, word (List.finRange (actors A F n).length) (actors A F n).get (b k) = z k := by
  have hb (k : κ) := (h k).fixedWord A (disp k)
  exact ⟨fun k => Classical.choose (hb k), fun k => (Classical.choose_spec (hb k)).1,
    fun k => (Classical.choose_spec (hb k)).2⟩

end Critical.Word
