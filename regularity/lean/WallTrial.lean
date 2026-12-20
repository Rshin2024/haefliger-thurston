import WallRelativeSolve

/-! The tentative row has the prescribed projection. The differential
of its vertical leading term has strictly smaller old degree. -/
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


variable (Y : Matrix (shape B) h)

def target (a : I × J) := Y.d (b.drop (node G a))

def trial (a : I × J) := front h X a + b.place (b.target Y a)

lemma target_grade (a : I × J) :
    b.target Y a ∈ graded (shape B) h (ht h l a-1) :=
  Y.grade (b.drop_grade (node_grade G (ht h l) a))

lemma target_old (a : I × J) :
    b.target Y a ∈ low (Normal B) h (old h a) := by
  obtain ⟨i,j⟩ := a
  rw [target,node]
  by_cases e : j=b.root.at0
  · subst j
    rw [drop_point,map_one,Matrix.d,total_basis]
    exact Y.small i
  · rw [drop_away _ _ e,map_zero];exact AddSubgroup.zero_mem _

lemma trial_drop (a : I × J) : b.drop (b.trial Y a) = b.target Y a := by
  rw [trial,map_add,drop_front,drop_place,zero_add]

lemma trial_prior : Below h X (b.trial Y) := by
  intro a
  rw [trial,add_sub_cancel_left]
  exact b.place_old (b.target_old Y a)

lemma trial_weight : Weights (shape G) (ht h l) (b.trial Y) :=
  fun a => AddSubgroup.add_mem _ (front_weight h X a) (b.place_grade (b.target_grade Y a))

lemma trial_zero {a : I × J} (u : ht h l a = 0) : b.trial Y a = 0 := by
  have t := b.target_old Y a
  have w := front_decrease h X a
  rw [u] at w
  rw [show old h a = 0 by dsimp [ht] at u;dsimp [old];omega] at t
  rw [trial,low_zero w,low_zero t,map_zero,add_zero]

lemma trial_small : Decreases (ht h l) (b.trial Y) := by
  intro a
  by_cases t : ht h l a = 0
  · rw [b.trial_zero Y t];exact AddSubgroup.zero_mem _
  have e := depth (b.trial_weight Y a)
  rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr t)] at e

lemma trial_error (p : Below h X g) (a : I × J) :
    run h l g (b.trial Y a) ∈ low (Normal G) (old h) (old h a) := by
  have t : front h X a ∈ low (Normal G) (old h) (old h a+1) :=
    sign_mem _ (col_old (Nat.lt_succ_self (h a.1)) _)
  have e := prior_run p t
  rw [d0_front,sub_zero] at e
  rw [trial,map_add]
  exact AddSubgroup.add_mem _ e (run_old p (b.place_old (b.target_old Y a)))

end Relative
end HaefligerThurston.Wall.Tuples
