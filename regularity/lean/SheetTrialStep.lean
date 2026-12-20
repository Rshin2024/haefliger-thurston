import SheetTrial

/-! The next correction and finite stopping criterion. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Wall Paths Cut Refinement Refinement.Tuples Finsupp
variable {I B A M : Type} [Ring A] [AddCommGroup M] {D : DGA A}
    {L : Shape D} {h : I → ℕ} {n k m c : ℕ}
    {W : Left L M} {X : Matrix L h} {lev : I → ℕ}
    {v : Col B I M} {l : List B} {i : I}
variable {z : Col B I M} {y e : ℕ → Col B I M}

namespace Trial
variable (u : Trial W X lev z y e)

include u in
theorem next [Fintype B] (T : Slice B I M) (a : Nearby X lev 1)
    (g : ∀ n, T.Splits lev n (e n)) :
    Trial W X lev z (T.correct y e) (T.residual W X e) := by
  have t (n : ℕ) : horizontal B I M (T.increment e n) - e (n+1) ∈
      far M (level lev) (n+1) := T.exact_on (g _) (u.lower _)
  refine ⟨T.remains u.stable u.errors,T.error_agrees W a u.errors,?_,?_,?_⟩
  · intro n
    rw [Slice.correct,Slice.residual,map_sub,sum_diff W X (T.increment e n)]
    convert far_mono (Nat.le_succ n) (AddSubgroup.sub_mem _ (u.equation (n+1)) (t n)) using 1
    abel
  · intro n
    have b := vertical_far W a (t n)
    rw [map_sub,u.closed,sub_zero] at b
    rw [Slice.residual,map_neg,commute_diff,neg_neg]
    exact b
  · intro n
    rw [Slice.residual,map_neg,vert_square,neg_zero]

include u in
theorem finish (f : ∀ n, e n = 0)
    (g : ∀ n, y n ∈ W.totalGrade (degree h) (k+1)) :
    Filling (level lev) (W.totalGrade (degree h) (k+1)) (run W X B) y z := by
  refine ⟨g,u.stable,?_⟩
  intro n
  have t := u.equation n
  rw [f,sub_zero] at t
  exact far_sub.mp t

end Trial
end HaefligerThurston.Sheets
