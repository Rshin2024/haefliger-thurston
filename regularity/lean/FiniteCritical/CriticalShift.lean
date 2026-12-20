import FiniteCritical.CriticalShiftCore
import FiniteCritical.WordCore

/-! # Exact commutator identity for the geometric slot construction -/

namespace Critical.Shift

open Equiv Set
open scoped commutatorElement

variable {X : Type*} {S : Set X} {F : ℕ → Perm X}
  {T U V : Perm X} {p q : ℕ → Perm X}

/-- One shift cancels every positive slot in the ambient permutation group. -/
theorem staircase (d : Track S F T)
    (hs : ∀ j, Supported S (p j)) (ht : ∀ j, Supported S (q j))
    (step : ∀ j, p j = q j * p (j+1))
    (u : Reads S F p U) (v : Reads S F (next q) V) :
    p 0 = ⁅U,T⁆ * V := by
  have arg := Reads.shift d (u.inv hs) (fun j => (hs j).inv)
  have core := (u.mul arg (next_supported (fun j => (hs j).inv))).mul v (next_supported ht)
  have first : (p 0 * next (fun j => (p j)⁻¹) 0 * next q 0) = p 0 := by simp [next]
  have s0 : Supported S (p 0 * next (fun j => (p j)⁻¹) 0 * next q 0) := by rw [first]; exact hs 0
  have eq := Reads.root_eq d core s0 (by
    intro j
    change p (j+1) * (p j)⁻¹ * q j = 1
    rw [step j,mul_inv_rev,← mul_assoc, mul_inv_cancel,one_mul,inv_mul_cancel])
  rw [first] at eq
  rw [commutatorElement_def]
  simpa only [mul_assoc] using eq.symm

/-- The two-commutator version of §8, with slots numbered from zero. -/
theorem two (d : Track S F T) {R x y : ℕ → Perm X} {A B : Perm X}
    (sr : ∀ j, Supported S (R j))
    (sx : ∀ j, Supported S (x j)) (sy : ∀ j, Supported S (y j))
    (step : ∀ j, R j = ⁅x j,y j⁆ * R (j+1))
    (u : Reads S F R U)
    (a : Reads S F (next x) A) (b : Reads S F (next y) B) :
    R 0 = ⁅U,T⁆ * ⁅A,B⁆ := by
  apply staircase d sr (fun j => (sx j).comm (sy j)) step u
  have eq : next (fun j => ⁅x j,y j⁆) = fun j => ⁅next x j,next y j⁆ := by
    funext j
    cases j <;> simp [next]
  rw [eq]
  exact a.comm b (next_supported sx) (next_supported sy)

variable {ι : Type*}

lemma Supported.word (is : List ι) {A B : ι → Perm X}
    (a : ∀ i, Supported S (A i)) (b : ∀ i, Supported S (B i)) :
    Supported S (Word.word is A B) := by
  induction is with
  | nil => exact Supported.one _
  | cons i is ih =>
    rw [Word.word_cons]
    exact ((a i).comm (b i)).mul ih

lemma Reads.word (is : List ι) {x y : ι → ℕ → Perm X} {A B : ι → Perm X}
    (sx : ∀ i j, Supported S (x i j)) (sy : ∀ i j, Supported S (y i j))
    (a : ∀ i, Reads S F (x i) (A i)) (b : ∀ i, Reads S F (y i) (B i)) :
    Reads S F (fun j => Word.word is (fun i => x i j) (fun i => y i j))
      (Word.word is A B) := by
  induction is with
  | nil => exact Reads.one _ _
  | cons i is ih =>
    simp only [Word.word_cons]
    exact ((a i).comm (b i) (sx i) (sy i)).mul ih
      (fun j => Supported.word is (fun k => sx k j) (fun k => sy k j))

/-- Pack a bounded row as one pair of columns for each commutator position.
The dilation rate can depend directly on the decay rate of the rows. -/
theorem bounded (d : Track S F T) (is : List ι)
    {R : ℕ → Perm X} {x y : ι → ℕ → Perm X} {A B : ι → Perm X}
    (sr : ∀ j, Supported S (R j))
    (sx : ∀ i j, Supported S (x i j)) (sy : ∀ i j, Supported S (y i j))
    (step : ∀ j, R j = Word.word is (fun i => x i j) (fun i => y i j) * R (j+1))
    (u : Reads S F R U)
    (a : ∀ i, Reads S F (next (x i)) (A i)) (b : ∀ i, Reads S F (next (y i)) (B i)) :
    R 0 = ⁅U,T⁆ * Word.word is A B := by
  let c (j : ℕ) := Word.word is (fun i => x i j) (fun i => y i j)
  have sc (j : ℕ) : Supported S (c j) :=
    Supported.word is (fun i => sx i j) (fun i => sy i j)
  apply staircase d sr sc step u
  have eq : next c = fun j => Word.word is (fun i => next (x i) j)
        (fun i => next (y i) j) := by
    funext j
    cases j with
    | zero => simp [next,Word.word]
    | succ j => rfl
  rw [eq]
  exact Reads.word is (fun i => next_supported (sx i)) (fun i => next_supported (sy i)) a b

end Critical.Shift
