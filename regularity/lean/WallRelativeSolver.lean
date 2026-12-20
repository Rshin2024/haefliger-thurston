import WallAdmissible

/-! Triangular correction by old degree. Its equations only require
the differential to be valid on the total heights already reached. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G B I J : Type} [Monoid G] [Monoid B]
    {h : I → ℕ} {l : J → ℕ} {n m r k q p : ℕ}
    {X : Matrix (shape G) l} {Y : Matrix (shape B) h}
    {φ : Map (shape G) (shape B)}

namespace Relative
variable {U V : Type} [AddCommGroup U] [AddCommGroup V]
    {x : Col (I × J) G} {z : Col J G} {y : Col I B} {i : I} {j : J}
    (b : Relative φ X)

variable {g : I × J → Col (I × J) G}


def residue (h : I → ℕ) (g : I × J → Col (I × J) G) :=
  AddMonoidHom.id _ - (run h l g).comp (b.rise h)

def correct (h : I → ℕ) (g : I × J → Col (I × J) G) : ℕ → Col (I × J) G →+ Col (I × J) G
  | 0 => 0
  | k+1 => b.rise h + (correct h g k).comp (b.residue h g)

lemma residue_eq (h : I → ℕ) (g : I × J → Col (I × J) G) (x : Col (I × J) G) :
    b.residue h g x = x - run h l g (b.rise h x) := rfl

lemma correct_succ (h : I → ℕ) (g : I × J → Col (I × J) G) (x : Col (I × J) G) (r : ℕ) :
    b.correct h g (r+1) x = b.rise h x + b.correct h g r (b.residue h g x) := by
  rw [correct];rfl

lemma correct_zero (h : I → ℕ) (g : I × J → Col (I × J) G) (x : Col (I × J) G) (r : ℕ) :
    b.drop (b.correct h g r x) = 0 := by
  induction r generalizing x with
  | zero => simp [correct]
  | succ r ih => rw [correct_succ,map_add,drop_rise,ih,add_zero]

lemma correct_grade (dg : Decreases (ht h l) g) (wg : Weights (shape G) (ht h l) g)
    (a : x ∈ graded (shape G) (ht h l) n) (r : ℕ) :
    b.correct h g r x ∈ graded (shape G) (ht h l) (n+1) := by
  induction r generalizing x with
  | zero => rw [correct,AddMonoidHom.zero_apply];exact AddSubgroup.zero_mem _
  | succ r ih =>
    rw [correct_succ,residue_eq]
    have u := b.rise_grade a
    exact AddSubgroup.add_mem _ u (ih (AddSubgroup.sub_mem _ a (total_graded dg wg u)))

lemma correct_old (p : Below h X g) (a : x ∈ low (Normal G) (old h) n) (r : ℕ) :
    b.correct h g r x ∈ low (Normal G) (old h) n := by
  induction r generalizing x with
  | zero => rw [correct,AddMonoidHom.zero_apply];exact AddSubgroup.zero_mem _
  | succ r ih =>
    rw [correct_succ,residue_eq]
    have u := b.rise_old a
    exact AddSubgroup.add_mem _ u (ih (AddSubgroup.sub_mem _ a (run_old p u)))

lemma descend (t : Below h X g) (a : x ∈ low (Normal G) (old h) (m+1))
    (v : b.drop x = 0) (d : run h l g x = 0) : b.residue h g x ∈ low (Normal G) (old h) m := by
  have y := prior_run t a
  rw [d,zero_sub] at y
  have u := prior_run t (b.rise_old a)
  have w := b.associated h v
  have e : b.residue h g x = b.rise h (d0 h X x) -
      (run h l g (b.rise h x) - d0 h X (b.rise h x)) := by
    rw [residue_eq,eq_sub_of_add_eq w];abel
  rw [e]
  exact AddSubgroup.sub_mem _ (b.rise_old ((low _ _ _).neg_mem_iff.mp y)) u

end Relative
end HaefligerThurston.Wall.Tuples
