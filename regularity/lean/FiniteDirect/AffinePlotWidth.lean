import FiniteDirect.AffinePlotCut
import Mathlib.Data.Nat.Choose.Sum

/-!
# Width with absolute multiplicities

A bound is witnessed by an expression in single signed generators.
It therefore counts every occurrence, including repeated indices.
The output can be read as an explicit finite list of signed terms.
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot.Stairs
open Refinement Refinement.Tuples

variable {X Y A B : Type} [AddCommGroup A] [AddCommGroup B]
  {m n k : ℕ}

/-- A signed expression in at most n generators satisfying P. -/
inductive Built (f : X → A) (P : X → Prop) : ℕ → A → Prop
  | zero : Built f P 0 0
  | atom {x : X} (h : P x) : Built f P 1 (f x)
  | neg {a : A} {m : ℕ} (h : Built f P m a) : Built f P m (-a)
  | add {a b : A} {m n : ℕ} (h : Built f P m a) (k : Built f P n b) :
      Built f P (m+n) (a+b)
  | le {a : A} {m n : ℕ} (h : Built f P m a) (e : m ≤ n) : Built f P n a

namespace Built
variable {f : X → A} {g : Y → B} {P Q : X → Prop} {S : Y → Prop} {a : A}

theorem signed (h : Built f P n a) :
    ∃ l : List (Bool × X), l.length ≤ n ∧ (∀ x ∈ l, P x.2) ∧
      (l.map (fun t => if t.1 then f t.2 else -f t.2)).sum = a := by
  induction h with
  | zero => exact ⟨[],le_rfl,by simp,rfl⟩
  | @atom x hx => exact ⟨[(true,x)],le_rfl,by simpa using hx,by simp⟩
  | neg h ih =>
    clear h
    obtain ⟨l,e,k,rfl⟩ := ih
    refine ⟨l.map (fun t => (!t.1,t.2)),by simpa using e,?_,?_⟩
    · intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      exact k t ht
    · clear e k
      induction l with
      | nil => simp
      | cons a l ih =>
        obtain ⟨b,x⟩ := a
        cases b <;> simp only [List.map_cons,List.sum_cons,ih] <;> simp [add_comm]
  | add _ _ ih ik =>
    obtain ⟨l,e,k,rfl⟩ := ih
    obtain ⟨l',e',k',rfl⟩ := ik
    refine ⟨l ++ l',by rw [List.length_append]; omega,?_,by rw [List.map_append,List.sum_append]⟩
    intro t ht
    exact (List.mem_append.mp ht).elim (k t) (k' t)
  | le _ h ih =>
    obtain ⟨l,e,k,rfl⟩ := ih
    exact ⟨l,e.trans h,k,rfl⟩

lemma enlarge (h : Built f P n a) (hp : ∀ x, P x → Q x) : Built f Q n a := by
  induction h with
  | zero => exact .zero
  | atom h => exact .atom (hp _ h)
  | neg _ ih => exact ih.neg
  | add _ _ ih ik => exact ih.add ik
  | le _ e ih => exact ih.le e

lemma parity (h : Built f P n a) (j : ℕ) : Built f P n (sign _ j a) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.neg

lemma map (h : Built f P n a) (F : A →+ B)
    (hf : ∀ x, P x → Built g S 1 (F (f x))) : Built g S n (F a) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | atom h => exact hf _ h
  | neg _ ih => rw [map_neg]; exact ih.neg
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | le _ e ih => exact ih.le e

lemma substitute (h : Built f P n a) (F : A →+ B)
    (hf : ∀ x, P x → Built g S k (F (f x))) : Built g S (n*k) (F a) := by
  induction h with
  | zero => rw [zero_mul,map_zero]; exact .zero
  | atom h => rw [one_mul]; exact hf _ h
  | neg _ ih => rw [map_neg]; exact ih.neg
  | add _ _ ih ik => rw [add_mul,map_add]; exact ih.add ik
  | le _ e ih => exact ih.le (Nat.mul_le_mul_right _ e)

lemma prepend_word {P Q : List X → Prop} {z : Raw X} (h : Built word P n z) (x : X)
    (he : ∀ l, P l → Q (x::l)) : Built word Q n (prepend x z) := by
  apply h.map
  intro l hl
  rw [Tuples.prepend_word]
  exact .atom (he l hl)

lemma reindex_word {P : List X → Prop} {Q : List Y → Prop} {z : Raw X}
    (h : Built word P n z) (φ : X → Y) (he : ∀ l, P l → Q (l.map φ)) :
    Built word Q n (reindex φ z) := by
  apply h.map
  intro l hl
  rw [Tuples.reindex_word]
  exact .atom (he l hl)

end Built
end FiniteOrderTools.AffinePlot.Stairs
