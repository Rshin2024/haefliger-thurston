import TelescopeRelations

/-! Finite truncation, its exact end term, and bounded-level stabilization. -/
noncomputable section
namespace HaefligerThurston.Telescope
open Wall Paths Refinement Finsupp Diagram
variable {G A I J : Type} [Group G] [Monoid A] {π : G →* A}
    {n m p : ℕ} {S : Ladder (Diagram.shape π)}
namespace Relations
variable (R : Relations S p)

def trunc (N : ℕ) := ∑ n ∈ Finset.range N, R.term n
def verticalSum (N : ℕ) := project π _ (R.trunc N)
def target (n : ℕ) := project π _ (R.source n)

lemma trunc_succ (N : ℕ) : R.trunc (N+1) = R.trunc N + R.term N :=
  Finset.sum_range_succ _ _

lemma grade_trunc (N : ℕ) : R.trunc N ∈ graded (Diagram.shape π) S.degree (p+1) :=
  sum_mem fun i _ => R.grade_term i

lemma height_trunc (N : ℕ) : R.trunc N ∈ low (Chains π) S.degree (p+1) :=
  sum_mem fun i _ => R.height_term i

lemma dimension (N : ℕ) :
    R.verticalSum N ∈ (vertical π).totalGrade S.degree (p+1) :=
  project_grade (R.grade_trunc N)

theorem finite_boundary (N : ℕ) :
    (vertical π).run S.totalMatrix (R.verticalSum N) = R.target 0 - R.target N := by
  rw [verticalSum,←project_chain]
  change project π S.Index (S.boundary (R.trunc N)) = _
  unfold target
  induction N with
  | zero => simp [trunc]
  | succ N ih =>
    rw [trunc_succ,map_add,map_add,ih,projected,sub_add_sub_cancel]

lemma source_off {i : S.Index} (e : S.time i ≠ n) : R.target n i = 0 := by
  rw [target,source,Ladder.includeAt,place_project]
  exact place_off _ _ (fun j a => e (by rw [a];rfl))

lemma term_off {i : S.Index} (e : S.time i ≠ n) : R.term n i = 0 := by
  rw [term,Finsupp.sub_apply,Ladder.includeAt,Ladder.suspend,
    place_off _ _ (fun j a => e (by rw [a];rfl)),
    place_off _ _ (fun j a => e (by rw [a];rfl)),sub_zero]

lemma stable {i : S.Index} (e : S.time i < n) (b : n ≤ m) :
    R.verticalSum n i = R.verticalSum m i := by
  induction m, b using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    rw [ih,verticalSum,verticalSum,trunc_succ,map_add,Finsupp.add_apply,project_apply _ i,
      project_apply _ i,term_off _ (ne_of_lt (e.trans_le h)),map_zero,add_zero]

theorem stable_boundary {i : S.Index} (e : S.time i < n) :
    (vertical π).run S.totalMatrix (R.verticalSum n) i = R.target 0 i := by
  rw [finite_boundary,Finsupp.sub_apply,R.source_off e.ne,sub_zero]

end Relations
end HaefligerThurston.Telescope
