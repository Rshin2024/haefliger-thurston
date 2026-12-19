import CutResidual

/-! The residual operator preserves total degree, and every partial
homotopy raises it by one. -/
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

lemma raised (a : v ∈ W.totalGrade (degree h) n) :
    P.totalH h v ∈ W.totalGrade (degree h) (n+1) := by
  apply each_mem
  rintro ⟨l,i⟩ e
  obtain ⟨u,t⟩ := W.entry a _ e
  rw [totalH_one]
  apply AddSubgroup.add_mem
  · exact W.single_grade (by omega) (sign_mem _ (P.rises t))
  · apply sum_mem
    intro b _
    apply W.single_grade _ (P.level b t)
    dsimp only [degree,List.length_cons] at *
    omega

lemma kept (a : v ∈ W.totalGrade (degree h) n) :
    (P.retreat X).q v ∈ W.totalGrade (degree h) n := by
  change v - run W X B (P.totalH h v) - P.totalH h (run W X B v) ∈ _
  have t := W.run_grade (matrix X B) (P.raised a)
  rw [Nat.add_sub_cancel] at t
  apply AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ a t)
  cases n with
  | zero =>
    rw [run,W.run_bottom _ a,map_zero]
    exact AddSubgroup.zero_mem _
  | succ k => exact P.raised (W.run_grade _ a)

lemma step_grade (a : v ∈ W.totalGrade (degree h) n) (k : ℕ) :
    (P.retreat X).step k v ∈ W.totalGrade (degree h) n := by
  induction k with
  | zero => exact a
  | succ k ih => exact P.kept X ih

lemma walk_grade (a : v ∈ W.totalGrade (degree h) n) (k : ℕ) :
    (P.retreat X).walk k v ∈ W.totalGrade (degree h) (n+1) := by
  induction k with
  | zero => exact AddSubgroup.zero_mem _
  | succ k ih =>
    rw [Retreat.walk_succ]
    exact AddSubgroup.add_mem _ ih (P.raised (P.step_grade X a k))

end Division
end HaefligerThurston.Cut
