import DiagramArrowRepair

/-! Lift every comparison in increasing order of the source
height. The two end differentials are fixed in advance. -/
noncomputable section
namespace HaefligerThurston.Wall
open Finsupp HaefligerThurston.Refinement
variable {I J K : Type} {A R : Type} [Ring A] [Ring R]
    {D : DGA A} {C : DGA R} {L : Shape D} {M : Shape C}
    {φ : Map L M} {h : I → ℕ} {l : J → ℕ} {n m r : ℕ}
    {X : Matrix L h} {Y : Matrix L l} {X' : Matrix M h} {Y' : Matrix M l}
    {x : I →₀ A} {y : J →₀ A} {g : I → J →₀ A}

namespace Split
variable (s : Split φ) (F : Arrow X' Y')


def growing : ℕ → I → J →₀ A
  | 0 => fun _ => 0
  | n+1 => fun i => if h i=n then s.repairArrow F (growing n) i else growing n i

lemma growth (n : ℕ) (i : I) : s.growing F (n+1) i =
    if h i=n then s.repairArrow F (s.growing F n) i else s.growing F n i := rfl

lemma unchanged {i : I} (e : h i < n) : s.growing F (n+1) i = s.growing F n i := by
  rw [growth,ite_eq_right e.ne]

lemma same_after {i : I} (e : h i < n) (a : n ≤ m) :
    s.growing F m i = s.growing F n i := by
  induction m,a using Nat.le_induction with
  | base => rfl
  | succ m l ih => rw [s.unchanged F (e.trans_le l),ih]

theorem grown (n : ℕ) : s.Ready F (s.growing F n) n := by
  induction n with
  | zero => exact ⟨fun _ => AddSubgroup.zero_mem _,fun _ t => (Nat.not_lt_zero _ t).elim,
      fun _ t => (Nat.not_lt_zero _ t).elim⟩
  | succ n ih =>
    refine ⟨?_,?_,?_⟩
    · intro i
      rw [growth]
      split
      · exact s.arrow_degree F ih.1 i
      · exact ih.1 i
    · intro i l'
      rw [apply_same (g':=s.growing F n) (h:=h)
        (fun j e => s.unchanged F e) (low_mono (Nat.le_of_lt_succ l') ((s.lifted X').small i))]
      rw [growth]
      split
      · exact repair_commutes ih (Nat.le_of_lt_succ l')
      · exact ih.2.1 i (by omega)
    · intro i l'
      rw [growth]
      split
      · exact s.project_arrow _ _ _
      · exact ih.2.2 i (by omega)

def liftArrow : Arrow (s.lifted X') (s.lifted Y') where
  row i := s.growing F (h i+1) i
  deg i := (s.grown F _).1 i
  chain i := by
    have v := (s.grown F (h i+1)).2.1 i (Nat.lt_succ_self _)
    refine v.trans (apply_same (h:=h) (r:=h i) ?_ ((s.lifted X').small i))
    intro j e
    exact s.same_after F (Nat.lt_succ_self (h j)) (Nat.succ_le_succ e.le)

theorem projectsArrow : (s.liftArrow F).Projects φ F :=
  fun i => (s.grown F _).2.2 i (Nat.lt_succ_self _)

end Split
end HaefligerThurston.Wall
