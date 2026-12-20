import TransportCore.WallSection

/-! Free columns with a degree for each basis label. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}


def pieces (P : I → AddSubgroup A) : AddSubgroup (I →₀ A) where
  carrier := {z | ∀ i, z i ∈ P i}
  zero_mem' := fun i => (P i).zero_mem
  add_mem' := fun {_ _} hx hy i => (P i).add_mem (hx _) (hy _)
  neg_mem' := fun {_} hx i => (P i).neg_mem (hx _)

lemma pieces_single {P : I → AddSubgroup A} {i : I} {a : A} (h : a ∈ P i) :
    single i a ∈ pieces P := by
  intro j
  by_cases e : i = j
  · subst j;rw [single_eq_same];exact h
  · rw [single_eq_of_ne (Ne.symm e)];exact (P j).zero_mem

lemma piece_value {P : I → AddSubgroup A} {z : I →₀ A} (h : z ∈ pieces P) (i : I) :
    z i ∈ P i := h i

variable {D : DGA A} (L : Shape D) (h : I → ℕ)

def part (L : Shape D) (h : I → ℕ) (n : ℕ) (i : I) : AddSubgroup A :=
  if h i ≤ n then L.grade (n-h i) else ⊥

def graded (L : Shape D) (h : I → ℕ) (n : ℕ) := pieces (part L h n)

def low (A : Type) [Ring A] (h : I → ℕ) (r : ℕ) : AddSubgroup (I →₀ A) :=
  pieces (fun i => if h i < r then ⊤ else ⊥)

lemma single_degree {i : I} {a : A} {k n : ℕ} (e : h i+k=n) (u : a ∈ L.grade k) :
    single i a ∈ graded L h n := by
  apply pieces_single
  rw [part,ite_eq_left (by omega),show n-h i = k by omega]
  exact u

lemma single_low {i : I} {a : A} {r : ℕ} (e : h i < r) : single i a ∈ low A h r := by
  apply pieces_single
  simp [e]

variable {L h} {n r : ℕ} {z : I →₀ A}

lemma low_iff :
    z ∈ low A h r ↔ ∀ i ∈ z.support, h i < r := by
  constructor
  · intro a i hi
    by_contra h'
    have d := piece_value a i
    rw [ite_eq_right h',AddSubgroup.mem_bot] at d
    exact mem_support_iff.mp hi d
  · intro a i
    by_cases e : z i = 0
    · rw [e];exact AddSubgroup.zero_mem _
    · simp [a i (mem_support_iff.mpr e)]

lemma degree_entry (hz : z ∈ graded L h n) (i : I) (e : i ∈ z.support) :
    h i ≤ n ∧ z i ∈ L.grade (n - h i) := by
  have d := piece_value hz i
  rw [part] at d
  split at d
  · exact ⟨by assumption,d⟩
  · exact False.elim (mem_support_iff.mp e (AddSubgroup.mem_bot.mp d))

lemma depth (hz : z ∈ graded L h n) : z ∈ low A h (n+1) :=
  low_iff.mpr fun i e => Nat.lt_succ_of_le (degree_entry hz i e).1

lemma low_mono {s : ℕ} (e : r ≤ s) : low A h r ≤ low A h s :=
  fun _ hv => low_iff.mpr fun i a => (low_iff.mp hv i a).trans_le e

lemma low_zero (hx : z ∈ low A h 0) : z = 0 := by
  ext i
  by_contra e
  exact Nat.not_lt_zero _ (low_iff.mp hx i (mem_support_iff.mpr e))

end FiniteOrderTools.Wall
