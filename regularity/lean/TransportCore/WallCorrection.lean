import TransportCore.WallCollect

/-! The correction preserves degree and admissible rectangles. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z : Type} {V : Type} [AddCommGroup V] {n m k : ℕ}

namespace Projector
variable (F : Projector X)

lemma adjust_up {a : Normal X} (h : a ∈ level X n) :
    F.adjust (n+1) a ∈ level X (n+1) := by
  induction n generalizing a with
  | zero =>
    rw [adjust.eq_2]
    refine conify_grade _ ?_ h
    intro z v
    rw [remainder_eq,adjust_zero,sub_zero]
    exact AddSubgroup.sub_mem _ v (F.deg v)
  | succ n ih =>
    rw [adjust.eq_2]
    refine conify_grade _ ?_ h
    intro z v
    rw [remainder_eq]
    exact AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ v (F.deg v)) (ih (d_level v))

lemma K_degree {a : Normal X} (h : a ∈ level X n) :
    F.K a ∈ level X (n+1) := by
  rw [K_val _ h,correct_eq]
  exact F.adjust_up ((level X n).sub_mem h (F.deg h))

variable {F} {S : Set X}

lemma Controlled.K {a : Normal X} (g : F.Controlled S m) (e : Limited S n k a) :
    Limited S (n+1) ((k+k*m^n)*(constant n*(m+1)^n)) (F.K a) := by
  have h : a ∈ level X n := by
    apply e.mem
    rintro _ ⟨l,u,_,rfl⟩
    exact simplex_grade u
  rw [K_val _ h]
  exact (g.cone e 0).1

end Projector
end FiniteOrderTools.Refinement.Tuples
