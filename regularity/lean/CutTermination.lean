import CutGrade

/-! Termination after at most 2n+1 passes in degree n. The integer
being decreased is old height minus the number of cuts. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

variable [Fintype B]
namespace Division
variable (P : Division W B) (X : Matrix L h)

variable {v : Col B I M}

lemma falling (a : v ∈ W.totalGrade (degree h) n) (k : ℕ) :
    (P.retreat X).step k v ∈ over M (fun p => k+h p.2 ≤ n+p.1.length) := by
  induction k with
  | zero =>
    rw [Retreat.step_zero,over_iff]
    intro i hi
    have t := (W.entry a i hi).1
    dsimp only [degree] at t
    omega
  | succ k ih =>
    rw [Retreat.step_succ]
    apply each_mem
    rintro ⟨l,i⟩ e
    have f := over_iff.mp ih (l,i) e
    rw [over_iff]
    intro p hp
    have g := over_iff.mp (P.residual X l i _) p hp
    dsimp only [prior] at g f
    omega

theorem stops (a : v ∈ W.totalGrade (degree h) n) (b : 2*n < k) :
    (P.retreat X).step k v = 0 := by
  apply Finsupp.ext
  intro p
  rw [Finsupp.zero_apply]
  by_contra e
  have g := mem_support_iff.mpr e
  have f := over_iff.mp (P.falling X a k) p g
  have t := (W.entry (P.step_grade X a k) p g).1
  dsimp only [degree] at t
  omega

def solve (n : ℕ) := (P.retreat X).walk (2*n+1)

theorem contraction (a : v ∈ W.totalGrade (degree h) n) :
    run W X B (P.solve X n v) + P.solve X n (run W X B v) = v := by
  have e := (P.retreat X).telescope (2*n+1) v
  rw [P.stops X a (Nat.lt_succ_self _),sub_zero] at e
  exact e

theorem primitive (a : v ∈ W.totalGrade (degree h) n) (b : run W X B v = 0) :
    run W X B (P.solve X n v) = v ∧
    P.solve X n v ∈ W.totalGrade (degree h) (n+1) := by
  have e := P.contraction X a
  rw [b,map_zero,add_zero] at e
  exact ⟨e,P.walk_grade X a _⟩

end Division
end HaefligerThurston.Cut
