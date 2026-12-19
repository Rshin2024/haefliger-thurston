import FourierAgeRecord
/-!
# From current-stage charges to the next cumulative degree
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Age
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Bridge.Scale
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι I J : Type} [Fintype ι] {D C k n m p r v ν : ℕ}
  {s i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {w : Col (I × J) (Actual ι)} {a b : Actual ι}
  {R : Scale (Actual ι)} {S : Tags I} {V : Tags J}
  {X : Matrix (shape (Actual ι)) h} {Y : Matrix (shape (Actual ι)) l}
  {Z : ℕ → Set (Lifts ι)} {U : Set (Lifts ι)}


lemma Ticket.spend {u v u' v' : ℕ → ℕ} (x : Ticket Z U ν C u v k a)
    (price : 2^k ≤ C) (same : ∀ i, i<ν → u' i=u i ∧ v' i=v i)
    (drop : ∀ i, ν≤ i → v' i < u' i) :
    Paid (updated Z ν U) (ν+1) C u' v' a := by
  obtain ⟨L,h,g,r,e⟩ := x
  refine ⟨L,⟨?_,?_⟩,fun x hx => ⟨Nat.lt_succ_of_le (r _ hx).1,(r _ hx).2⟩,e⟩
  · intro i
    rcases lt_or_ge i ν with hi|hi
    · rw [(same i hi).1,(same i hi).2];exact (h _ hi).1
    · exact (drop _ hi).le
  · intro i
    rcases lt_trichotomy i ν with hi|hi|hi
    · rw [(same i hi).1,(same i hi).2];exact (h _ hi).2
    · subst i
      exact (g.trans price).trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt (drop ν le_rfl)))
    · have he : i ∉ ages L := by
        intro e
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp e
        exact hi.not_ge (r _ hx).1
      rw [List.count_eq_zero_of_not_mem he];exact Nat.zero_le _

def Source (R : Scale (Actual ι)) (D : ℕ) (U : Set (Lifts ι)) :=
  ∀ a, R.near D false a 1 → ∃ g∈U, (torus ι).ρ g=a

def Source.rule (u : Source R D U) (Z : ℕ→Set (Lifts ι)) (g : Grades h ν) (C : ℕ) :
    Rule R I D where
  ok k i j a := Ticket Z U ν C (g.val i) (g.val j) k a
  mono e h := h.mono e
  compose x y := x.comp y
  fresh e h _ := by
    obtain ⟨v,hv,eq⟩ := u _ (R.mono e h)
    rw [←eq];exact Ticket.fresh hv

def PaidAt (Z : ℕ → Set (Lifts ι)) (ν C : ℕ) (w : ℕ→ℕ)
    (v : I → ℕ→ℕ) : AddSubgroup (Col I (Actual ι)) :=
  full (fun t => ∀ a∈t.2.val, Paid Z ν C w (v t.1) a)

def Old (X : Matrix (shape (Actual ι)) h) (S : Tags I) (Z : ℕ→Set (Lifts ι))
    (g : Grades h ν) (C p D : ℕ) :=
  ∀ k i, h i≤p → S.ok k i → k≤D →
    X.row i ∈ PaidAt Z ν C (g.val i) g.val

lemma Old.paid {g : Grades h ν} (v : Old X S Z g C p D) (u : Source R D U) :
    (u.rule Z g C).Rows id S h X.row p 0 :=
  fun k i e w d _ ht _ ha => Ticket.old (full_mem (v k i e w d) ht _ ha)

lemma Ticket.newRow {g : Grades h ν} {u v : I × J}
    (x : Ticket Z U ν C (g.val u.1) (g.val v.1) k a)
    (price : 2^k ≤ C) (drop : ht h l v < ht h l u) :
    Paid (updated Z ν U) (ν+1) C ((g.raise l).val u) ((g.raise l).val v) a := by
  apply x.spend price
  · intro i hi;simp [Grades.raise,hi]
  · intro i hi;simp only [Grades.raise,ite_eq_right hi.not_gt];exact drop

lemma Ticket.backRow {g : Grades h ν} {u : I × J}
    (x : Ticket Z U ν C (g.val u.1) (g.val i) k a)
    (price : 2^k ≤ C) (drop : h i < ht h l u) :
    Paid (updated Z ν U) (ν+1) C ((g.raise l).val u) (g.val i) a := by
  apply x.spend price
  · intro r hr;simp only [Grades.raise,ite_eq_left hr,and_self]
  · intro r hr;simp only [Grades.raise,ite_eq_right hr.not_gt,g.stop i r hr];exact drop

end HaefligerThurston.Fourier.Tower.Age
