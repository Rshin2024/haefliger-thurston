import TransportCore.WallRepair

/-! Lifting a semifree differential through a split chain projection.
The construction at a basis element of height t calls the explicit
cycle repair only on lower basis degrees. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

open FiniteOrderTools.Refinement
variable {R : Type} [Ring R] {D : DGA A} {C : DGA R}
    {L : Shape D} {M : Shape C} {h : I → ℕ} {n r : ℕ} {z : I →₀ A}
    {g : I → I →₀ A}


structure Matrix (L : Shape D) (h : I → ℕ) where
  row : I → I →₀ A
  small : Decreases h row
  homogeneous : Weights L h row
  flat : ∀ i, total D h row (row i) = 0

namespace Split
variable {φ : Map L M} (b : Split φ) (Y : Matrix M h)

def stage : ℕ → I → (I →₀ A)
  | 0 => fun _ => 0
  | t+1 => fun i => if h i = t then b.repair h (stage t) t (Y.row i) else stage t i

lemma stage_new (i : I) : b.stage Y (h i+1) i =
    b.repair h (b.stage Y (h i)) (h i) (Y.row i) := by rw [stage];exact ite_eq_left rfl

lemma stage_old {i : I} (l : h i < r) :
    b.stage Y (r+1) i = b.stage Y r i := by rw [stage];exact ite_eq_right l.ne

lemma stable {r t : ℕ} (le : r ≤ t) {i : I} (e : h i < r) : b.stage Y t i = b.stage Y r i := by
  induction t,le using Nat.le_induction with
  | base => rfl
  | succ t le ih => rw [stage_old _ _ (e.trans_le le),ih]

def Correct (r : ℕ) := Decreases h (b.stage Y r) ∧ Weights L h (b.stage Y r) ∧
    Flat D h (b.stage Y r) r ∧ ∀ i, h i < r → φ.send (b.stage Y r i) = Y.row i

theorem correct (r : ℕ) : b.Correct Y r := by
  induction r with
  | zero =>
    exact ⟨fun _ => AddSubgroup.zero_mem _,fun _ => AddSubgroup.zero_mem _,
      fun _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ r ih =>
    obtain ⟨dg,wg,p,e⟩ := ih
    have ds (i : I) : b.stage Y (r+1) i ∈ low A h (h i) := by
      rw [stage]
      dsimp only
      split
      · rename_i eq
        subst r
        exact b.repair_low dg (Y.small i)
      · exact dg i
    have wd (i : I) : b.stage Y (r+1) i ∈ graded L h (h i-1) := by
      rw [stage]
      dsimp only
      split
      · exact b.repair_grade dg wg (Y.homogeneous i) r
      · exact wg i
    refine ⟨ds,wd,?_,?_⟩
    · intro i le
      rw [total_same D (h:=h) (r:=r) (g':=b.stage Y r)
        (fun j t => b.stage_old Y t) (low_mono (Nat.le_of_lt_succ le) (ds i))]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ le) with l|u
      · rw [b.stage_old Y l]; exact p i l
      · subst r
        rw [stage_new]
        exact b.repair_cycle dg wg e p (Y.small i) (Y.flat i)
    · intro i le
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ le) with l|u
      · rw [b.stage_old Y l]; exact e i l
      · subst r;rw [b.stage_new,b.projects]

def lifted : Matrix L h where
  row i := b.stage Y (h i+1) i
  small i := (b.correct Y _).1 i
  homogeneous i := (b.correct Y _).2.1 i
  flat i := by
    have e := b.correct Y (h i+1)
    have l : b.stage Y (h i+1) i ∈ low A h (h i+1) :=
      low_mono (Nat.le_succ _) (e.1 i)
    refine (total_same D (g':=b.stage Y (h i+1)) (h:=h) ?_ l).trans
      (e.2.2.1 i (Nat.lt_succ_self _))
    intro j hj
    exact (b.stable Y (Nat.succ_le_of_lt hj) (Nat.lt_succ_self _)).symm

theorem lifted_projects (i : I) : φ.send ((b.lifted Y).row i) = Y.row i :=
  (b.correct Y (h i+1)).2.2.2 _ (Nat.lt_succ_self _)

end Split
end FiniteOrderTools.Wall
