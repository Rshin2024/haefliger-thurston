import TelescopeMatrix
import DiagramProject
import DiagramLiftLink

/-! A sequence of successive equations modulo constant right translations. -/
noncomputable section
namespace HaefligerThurston.Telescope
open Wall Paths Refinement Finsupp Diagram
variable {G A I J : Type} [Group G] [Monoid A] {π : G →* A}
    {n m p : ℕ} {S : Ladder (Diagram.shape π)}

lemma place_project (f : I → J) (x : I →₀ Chains π) :
    project π J (place f x) = place f (project π I x) := by
  apply column_eq ((project π J).comp (place f)) ((place f).comp (project π I))
  intro i _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,place_one,project_single,project_single,
    place_one]

lemma place_rel (f : I → J) {x : I →₀ Chains π} (e : x ∈ rel (constantMap π) I) :
    project π J (place f x) = 0 := by rw [place_project,project_zero e,map_zero]

structure Relations (S : Ladder (Diagram.shape π)) (p : ℕ) where
  cycle : ∀ n, S.basis n →₀ Chains π
  link : ∀ n, S.basis n →₀ Chains π
  cycle_degree : ∀ n, cycle n ∈ graded (Diagram.shape π) (S.height n) p
  link_degree : ∀ n, link n ∈ graded (Diagram.shape π) (S.height n) (p+1)
  cycle_low : ∀ n, cycle n ∈ low (Chains π) (S.height n) p
  link_low : ∀ n, link n ∈ low (Chains π) (S.height n) p
  closed : ∀ n, (S.matrix n).d (cycle n) ∈ rel (constantMap π) (S.basis n)
  joined : ∀ n, cycle n - (S.arrow n).apply (cycle (n+1)) - (S.matrix n).d (link n) ∈
    rel (constantMap π) (S.basis n)

namespace Relations
variable (R : Relations S p)

def term (n : ℕ) := S.includeAt n (R.link n) - S.suspend n (R.cycle (n+1))

def source (n : ℕ) := S.includeAt n (R.cycle n)

lemma grade_term (n : ℕ) : R.term n ∈ graded (Diagram.shape π) S.degree (p+1) :=
  AddSubgroup.sub_mem _ (S.include_grade n (R.link_degree n))
    (S.suspend_grade n (R.cycle_degree (n+1)))

lemma height_term (n : ℕ) : R.term n ∈ low (Chains π) S.degree (p+1) :=
  AddSubgroup.sub_mem _ (low_mono (Nat.le_succ p)
    (place_low (r:=0) (fun _ => rfl) (R.link_low n)))
      (place_low (r:=1) (fun _ => rfl) (R.cycle_low (n+1)))

lemma grade_source (n : ℕ) : R.source n ∈ graded (Diagram.shape π) S.degree p :=
  S.include_grade n (R.cycle_degree _)

lemma projected (n : ℕ) :
    project π S.Index (S.boundary (R.term n)) =
      project π S.Index (R.source n) - project π S.Index (R.source (n+1)) := by
  have a : project π S.Index (S.includeAt n _) = 0 :=
    place_rel (Ladder.Index.level n) (R.joined n)
  have b : project π S.Index (S.suspend n _) = 0 :=
    place_rel (Ladder.Index.shift n) (R.closed (n+1))
  rw [map_sub,map_sub,map_sub,map_sub,sub_eq_zero] at a
  rw [term,source,source,map_sub,S.ordinary,S.shifted,map_sub,map_sub,map_sub,b,sub_zero,←a]
  abel

end Relations
end HaefligerThurston.Telescope
