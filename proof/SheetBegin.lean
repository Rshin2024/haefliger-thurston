import SheetTrialStep

/-! The initial trial is concentrated on the empty sheet list. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Wall Paths Cut Refinement Refinement.Tuples Finsupp
variable {I B A M : Type} [Ring A] [AddCommGroup M] {D : DGA A}
    {L : Shape D} {h : I → ℕ} {n k m c : ℕ}
    {W : Left L M} {X : Matrix L h} {lev : I → ℕ}
    {v : Col B I M} {l : List B} {i : I}
variable {z : Col B I M} {y e : ℕ → Col B I M}

lemma far_base {u : I →₀ M} (b : u ∈ far M lev n) :
    line ([]:List B) u ∈ far M (level lev) n := by
  apply over_image b
  intro i e z
  rw [line_one]
  apply over_one
  exact e

def initial (B : Type) (u : ℕ → I →₀ M) (n : ℕ) : Col B I M :=
  line [] (u (n+1))

def defect (W : Left L M) (X : Matrix L h) (B : Type)
    (u : ℕ → I →₀ M) (q : I →₀ M) (n : ℕ) : Col B I M :=
  line [] (W.run X (u (n+1)) - q)

theorem begin_trial (B : Type) {u : ℕ → I →₀ M} {q : I →₀ M}
    (p : Window lev u) (a : Nearby X lev 1) (w : W.run X q=0) :
    Trial W X lev (line [] q) (initial B u) (defect W X B u q) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro n m b
    apply far_sub.mp
    rw [initial,initial,←map_sub]
    exact far_base (far_mono (Nat.le_succ _) (far_sub.mpr (p _ _ (Nat.succ_le_succ b))))
  · intro n m b
    apply far_sub.mp
    rw [defect,defect,←map_sub,sub_sub_sub_cancel_right,←map_sub]
    exact far_base (far_step _ _ a (far_sub.mpr (p _ _ (Nat.succ_le_succ b))))
  · intro n
    rw [initial,defect,run_start,←map_sub,sub_self]
    exact AddSubgroup.zero_mem _
  · intro n
    rw [defect,horiz_line,faces_nil,map_zero,AddMonoidHom.zero_apply]
    exact AddSubgroup.zero_mem _
  · intro n
    rw [defect,vert_line,map_sub,W.run_sq,w,sub_zero,map_zero,map_zero]

end HaefligerThurston.Sheets
