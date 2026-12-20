import SheetRange

/-! Iterating a prescribed-boundary correction. The new error is
entirely in the next sheet degree. Both its horizontal and vertical
cycle identities are propagated by the matrix equations. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Wall Paths Cut Refinement Refinement.Tuples Finsupp
variable {I B A M : Type} [Ring A] [AddCommGroup M] {D : DGA A}
    {L : Shape D} {h : I → ℕ} {n k m c : ℕ}
    {W : Left L M} {X : Matrix L h} {lev : I → ℕ}
    {v : Col B I M} {l : List B} {i : I}
variable {z : Col B I M} {y e : ℕ → Col B I M}

structure Trial (W : Left L M) (X : Matrix L h) (lev : I → ℕ)
    (z : Col B I M) (y e : ℕ → Col B I M) : Prop where
  stable : Window (level lev) y
  errors : Window (level lev) e
  equation : ∀ n, run W X B (y n) - z - e n ∈ far M (level lev) n
  lower : ∀ n, horizontal B I M (e n) ∈ far M (level lev) n
  closed : ∀ n, vertical W X B (e n) = 0

variable [Fintype B]
namespace Slice
variable (T : Slice B I M)
def increment (e : ℕ → Col B I M) (n : ℕ) := T.cone (e (n+1))
def correct (y e : ℕ → Col B I M) (n : ℕ) := y (n+1) - T.increment e n
def residual (W : Left L M) (X : Matrix L h) (e : ℕ → Col B I M) (n : ℕ) :=
  -vertical W X B (T.increment e n)

lemma difference (s : Window (level lev) e) (u : n≤m) :
    T.increment e n - T.increment e m ∈ far M (level lev) (n+1) := by
  rw [increment,increment,←map_sub]
  exact T.stays (far_sub.mpr (s _ _ (Nat.succ_le_succ u)))

lemma remains (p : Window (level lev) y) (q : Window (level lev) e) :
    Window (level lev) (T.correct y e) := by
  intro n m u
  apply far_sub.mp
  rw [correct,correct,sub_sub_sub_comm]
  exact far_mono (Nat.le_succ _) (AddSubgroup.sub_mem _
    (far_sub.mpr (p _ _ (Nat.succ_le_succ u))) (T.difference q u))

lemma error_agrees (W : Left L M) (a : Nearby X lev 1) (q : Window (level lev) e) :
    Window (level lev) (T.residual W X e) := by
  intro n m u
  apply far_sub.mp
  rw [residual,residual,neg_sub_neg,←map_sub,←neg_sub]
  exact vertical_far W a (AddSubgroup.neg_mem _ (T.difference q u))

end Slice
end HaefligerThurston.Sheets
