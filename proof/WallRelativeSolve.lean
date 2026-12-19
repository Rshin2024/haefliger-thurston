import WallRelativeSolver

/-! A cycle supported in the current range and the projection
kernel is filled by descent, without increasing the old height. -/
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

variable {b} (u : b.Admissible Y g r)

namespace Admissible
include u

lemma weight (a : x ∈ graded (shape G) (ht h l) n) :
    run h l g x ∈ graded (shape G) (ht h l) (n-1) :=
  total_graded u.dec u.wt a

lemma square (a : x ∈ graded (shape G) (ht h l) n) (e : n < r) :
    run h l g (run h l g x) = 0 :=
  total_sq u.dec u.wt u.flat (low_mono e (depth a))

lemma push (a : x ∈ graded (shape G) (ht h l) n) (e : n < r) :
    b.drop (run h l g x) = Y.d (b.drop x) :=
  u.projects.pass (low_mono e (depth a))

theorem solve (a : x ∈ graded (shape G) (ht h l) n) (e : n+1 < r)
    (v : x ∈ low (Normal G) (old h) m) (d : b.drop x = 0)
    (w : run h l g x = 0) : run h l g (b.correct h g m x) = x := by
  induction m generalizing x with
  | zero => rw [low_zero v,map_zero,map_zero]
  | succ m ih =>
    have c := b.descend u.prior v d w
    have t : b.residue h g x ∈ graded (shape G) (ht h l) n := by
      rw [residue_eq];exact AddSubgroup.sub_mem _ a (u.weight (b.rise_grade a))
    have y : b.drop (b.residue h g x) = 0 := by
      rw [residue_eq,map_sub,u.push (b.rise_grade a) e,drop_rise,map_zero,d,sub_zero]
    have z : run h l g (b.residue h g x) = 0 := by
      rw [residue_eq,map_sub,u.square (b.rise_grade a) e,w,sub_zero]
    rw [correct_succ,map_add,ih t c y z,residue_eq,add_sub_cancel]

end Admissible

lemma source_depth (a : x ∈ graded (shape G) (ht h l) n) :
    x ∈ low (Normal G) (old h) (n+1) := by
  apply low_iff.mpr
  intro p e
  exact Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans (degree_entry a p e).1)

end Relative
end HaefligerThurston.Wall.Tuples
