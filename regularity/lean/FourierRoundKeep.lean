import FourierRoundPrior
/-!
# Reserving enough local levels to retain a differential closure
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Round
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι I J : Type} [Fintype ι] {D C k n m p r v ν L : ℕ}
  {s i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I (Actual ι)} {w : Col (I × J) (Actual ι)} {a b : Actual ι}
  {S : Scale.Tags I} {V : Scale.Tags J} {F : Set I} {P : Wall.Price}
  {X : Matrix (shape (Actual ι)) h} {Y : Matrix (shape (Actual ι)) l}
  {Z : ℕ → Set (Lifts ι)} {U : Set (Lifts ι)} {δ : ℝ}
  {g : Age.Grades h ν}

def jump (p : ℕ) := Scale.expense p+3

def kept (S : Scale.Tags I) (h : I→ℕ) (p D : ℕ) :=
  {i | h i < p ∧ ∃ k, S.ok k i ∧ k+(h i+1)*jump p ≤ D}

lemma kept_of (e : h i < p) (a : S.ok k i) (d : k+p*jump p≤D) : i ∈ kept S h p D :=
  ⟨e,k,a,(Nat.add_le_add_left (Nat.mul_le_mul_right _ e) _).trans d⟩

lemma budget (h : I → ℕ) (i : I) (e : k+(h i+1)*jump p ≤ D) :
    k+jump p ≤ D := by
  rw [Nat.succ_mul] at e
  omega

lemma descend {j : I} (e : k+(h i+1)*jump p≤D)
    (a : S.ok (k+jump p) j) (f : h j < h i) (hi : h i < p) :
    j ∈ kept S h p D := by
  have w : (h j+1)*jump p≤h i*jump p := Nat.mul_le_mul_right (jump p) f
  rw [Nat.succ_mul] at e
  exact ⟨f.trans hi,k+jump p,a,by omega⟩

lemma closed {R : Scale (Actual ι)} {τ : I → Bool}
    (u : ∀ k i, h i < p → S.ok k i → k+jump p ≤ D →
      R.batch S h τ (k+jump p) false (h i-1) (X.row i)) :
    Closed X (kept S h p D) := by
  rintro i ⟨hi,k,hk,d⟩ t ht
  have s := term_at Scale.pure_slot (u k i hi hk (budget h i d)) ht
  exact descend d s.read.1 (Age.Rule.pin_drop (X.small i) ht) hi

lemma width {R : Scale (Actual ι)} {τ : I→Bool} {o : Bool}
    (u : R.batch S h τ k o n x) (e : k≤D) :
    Terms Scope.piece (R.price.w D) x :=
  (Terms.relax u Scale.pure_slot).enlarge (R.price.mono e)

lemma tag {R : Scale (Actual ι)} {τ : I→Bool} {o : Bool}
    (u : R.batch S h τ k o n x) (a : k+p*jump p≤D) (e : n<p) :
    ∀ t∈(pack x).support, t.1 ∈ kept S h p D := by
  intro t ht
  obtain ⟨s,_,_,_,v⟩ := (term_at Scale.pure_slot u ht).read
  have := List.length_pos_iff.mpr t.2.property.1
  exact kept_of (by omega) s a

end HaefligerThurston.Fourier.Tower.Round
