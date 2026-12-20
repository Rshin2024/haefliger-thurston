import TransportCore.WallTransfer

/-! Keeping the admissibility of each occurrence and an integral width
bound simultaneously. The radius index is allowed to encode a common
support restriction. Each step can square the previous width budget. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

open FiniteOrderTools.Refinement
variable {R : Type} [Ring R] {D : DGA A} {C : DGA R}
    {L : Shape D} {M : Shape C} {h : I → ℕ} {n r : ℕ} {z : I →₀ A}
    {g : I → I →₀ A}


open FiniteOrderTools.Refinement.Tuples (Terms)
variable {k j t p q : ℕ}


structure Price where
  w : ℕ → ℕ
  one : ∀ i, 1 ≤ w i
  times : ∀ i, w i * w i ≤ w (i+1)
  plus : ∀ i, w i + w i ≤ w (i+1)

lemma Price.mono (P : Price) : Monotone P.w :=
  monotone_nat_of_le_succ fun i => (Nat.le_add_right _ _).trans (P.plus i)

structure Pool (P : Price) (D : DGA A) where
  atom : ℕ → A → Prop
  weaken : ∀ {k j a}, k ≤ j → atom k a → atom j a
  unit : ∀ k, atom k 1
  d : ∀ k a, atom k a → Terms (atom (k+1)) (P.w k) (D.d a)
  mul : ∀ k a b, atom k a → atom k b → Terms (atom (k+1)) (P.w k) (a*b)

structure Labels (h : I → ℕ) (p : ℕ) where
  ok : ℕ → I → Prop
  weaken : ∀ {k j i}, k ≤ j → ok k i → ok j i
  height : ∀ {k i}, ok k i → h i ≤ p

namespace Pool
variable {P : Price} (V : Pool P D) (B : Labels h p)

def cell (k : ℕ) (z : I →₀ A) := ∃ i a, B.ok k i ∧ V.atom k a ∧ z = single i a

def packet (k : ℕ) (z : I →₀ A) := Terms (V.cell B k) (P.w k) z

def rows (g : I → I →₀ A) (q : ℕ) :=
  ∀ k i, B.ok k i → V.packet B (k+q) (g i)

def fast (X : Matrix L h) (u : X.Filler) (q : ℕ) :=
  ∀ n, n < p → ∀ k z, z ∈ graded L h n → V.packet B k z →
    V.packet B (k+q) (u.value n z)

variable {V B}

lemma cell_raise {x : I →₀ A} (e : k ≤ j) (a : V.cell B k x) :
    V.cell B j x := by
  obtain ⟨i,b,f,v,rfl⟩ := a
  exact ⟨_,_,B.weaken e f,V.weaken e v,rfl⟩

lemma widen (e : k ≤ j) (a : V.packet B k z) : V.packet B j z :=
  (Terms.relax a (fun _ => cell_raise e)).enlarge (P.mono e)

lemma packet_zero (V : Pool P D) (B : Labels h p) (k : ℕ) :
    V.packet B k 0 := Terms.empty

lemma packet_add {y : I →₀ A} (a : V.packet B k z) (b : V.packet B k y) :
    V.packet B (k+1) (z+y) :=
  ((Terms.add a b).relax (fun _ => cell_raise (Nat.le_succ k))).enlarge (P.plus k)

lemma packet_sub {y : I →₀ A} (a : V.packet B k z) (b : V.packet B k y) :
    V.packet B (k+1) (z-y) :=
  ((Terms.sub a b).relax (fun _ => cell_raise (Nat.le_succ k))).enlarge (P.plus k)

lemma row_raise (a : V.rows B g q) (e : q ≤ j) : V.rows B g j :=
  fun _ _ v => widen (Nat.add_le_add_left e _) (a _ _ v)

end Pool
end FiniteOrderTools.Wall
