import WallTrial

/-! A corrected row at any height up to the next one. -/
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


def amend (Y : Matrix (shape B) h) (g : I × J → Col (I × J) G) (a : I × J) :=
  b.trial Y a - b.correct h g (old h a) (run h l g (b.trial Y a))

lemma amend_drop (Y : Matrix (shape B) h) (g : I × J → Col (I × J) G) (a : I × J) :
    b.drop (b.amend Y g a) = b.target Y a := by
  rw [amend,map_sub,correct_zero,trial_drop,sub_zero]

variable {b} (u : b.Admissible Y g r)
namespace Admissible
include u

lemma amend_prior : Below h X (b.amend Y g) := by
  intro a
  rw [amend,sub_right_comm]
  exact AddSubgroup.sub_mem _ (b.trial_prior Y a)
    (b.correct_old u.prior (b.trial_error Y u.prior a) _)

lemma amend_weight : Weights (shape G) (ht h l) (b.amend Y g) := by
  intro a
  have t := b.trial_weight Y a
  rw [amend]
  by_cases e : ht h l a-1 = 0
  · rw [e] at t ⊢
    rw [run,total_bottom u.dec t,map_zero,sub_zero]
    exact t
  · have p := b.correct_grade u.dec u.wt (u.weight t) (old h a)
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr e)] at p
    exact AddSubgroup.sub_mem _ t p

lemma amend_small : Decreases (ht h l) (b.amend Y g) := by
  intro a
  by_cases e : ht h l a = 0
  · rw [amend,b.trial_zero Y e,map_zero,map_zero,sub_zero];exact AddSubgroup.zero_mem _
  have u' := depth (u.amend_weight a)
  rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr e)] at u'

theorem amend_cycle {a : I × J} (e : ht h l a ≤ r) :
    run h l g (b.amend Y g a) = 0 := by
  have t := b.trial_weight Y a
  rw [amend]
  by_cases k : ht h l a-1 = 0
  · rw [k] at t
    have z : run h l g (b.trial Y a) = 0 := total_bottom u.dec t
    rw [z,map_zero,sub_zero,z]
  · have low := low_mono e (b.trial_small Y a)
    have pr : b.drop (run h l g (b.trial Y a)) = 0 := by
      rw [u.projects.pass low,b.trial_drop,target,Y.square]
    have sq : run h l g (run h l g (b.trial Y a)) = 0 :=
      total_sq u.dec u.wt u.flat low
    rw [map_sub,u.solve (u.weight t) (by omega) (b.trial_error Y u.prior a) pr sq,sub_self]

end Admissible
end Relative
end HaefligerThurston.Wall.Tuples
