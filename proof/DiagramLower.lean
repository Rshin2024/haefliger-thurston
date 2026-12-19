import DiagramBalanced

/-! A homotopy of the evaluation kernel before and after
coinvariants. The number of sweeps is the basis-height cutoff. -/
noncomputable section
namespace HaefligerThurston.Wall
open Finsupp HaefligerThurston.Refinement
variable {I J K : Type} {A R : Type} [Ring A] [Ring R]
    {D : DGA A} {C : DGA R} {L : Shape D} {M : Shape C}
    {φ : Map L M} {h : I → ℕ} {l : J → ℕ} {n m r : ℕ}
    {X : Matrix L h} {Y : Matrix L l} {X' : Matrix M h} {Y' : Matrix M l}
    {x : I →₀ A} {y : J →₀ A} {g : I → J →₀ A}

variable {G : Type} [Monoid G] {μ : G →* A} {ν : G →* R}

namespace Split
variable (s : Split φ) (X : Matrix L h)


lemma sweep_val (x : I →₀ A) :
    (s.sweep X).q x = x - X.d (s.vertical h x) - s.vertical h (X.d x) := rfl

lemma sweep_lower (u : φ.send x = 0) (a : x ∈ low A h (r+1)) :
    (s.sweep X).q x ∈ low A h r := by
  have e : (s.sweep X).q x =
      -extend X.row (s.vertical h x) - s.vertical h (extend X.row x) := by
    have w := s.vertical_contract h u
    rw [s.sweep_val X,Matrix.d,total,AddMonoidHom.add_apply,AddMonoidHom.add_apply,
      map_add,eq_sub_of_add_eq w]
    abel
  rw [e]
  exact AddSubgroup.sub_mem _
    (AddSubgroup.neg_mem _ (extension_low X.small (s.vertical_low a)))
    (s.vertical_low (extension_low X.small a))

variable {s X} (w : X.Port X' φ)
include w

lemma sweep_pass (s : Split φ) (x : I →₀ A) :
    φ.send ((s.sweep X).q x) = φ.send x := by
  rw [sweep_val,map_sub,map_sub,X.passes X' φ w,vertical_send,vertical_send,
    map_zero,sub_zero,sub_zero]

lemma swept_zero (s : Split φ) (u : φ.send x = 0) (a : x ∈ low A h r) :
    (s.sweep X).step r x = 0 := by
  induction r generalizing x with
  | zero => exact low_zero a
  | succ r ih =>
    rw [Retreat.step_next]
    exact ih ((sweep_pass w s _).trans u) (s.sweep_lower X u a)

end Split

namespace Split
variable (s : Split φ) (X : Matrix L h)

lemma walk_pass (r : ℕ) (x : I →₀ A) : φ.send ((s.sweep X).walk r x) = 0 := by
  induction r with
  | zero => rw [Retreat.walk_zero,map_zero]
  | succ r ih =>
    rw [Retreat.walk_succ,map_add,ih,zero_add];exact s.vertical_send _ _

lemma sweep_degree (a : x ∈ graded L h n) : (s.sweep X).q x ∈ graded L h n := by
  rw [sweep_val]
  refine AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ a (X.grade (s.vertical_graded a))) ?_
  cases n with
  | zero => rw [Matrix.d,total_bottom X.small a,map_zero];exact AddSubgroup.zero_mem _
  | succ n => exact s.vertical_graded (X.grade a)

lemma swept_degree (r : ℕ) (a : x ∈ graded L h n) :
    (s.sweep X).step r x ∈ graded L h n := by
  induction r with
  | zero => exact a
  | succ r ih => exact s.sweep_degree X ih

lemma walk_degree (r : ℕ) (a : x ∈ graded L h n) :
    (s.sweep X).walk r x ∈ graded L h (n+1) := by
  induction r with
  | zero => rw [Retreat.walk_zero];exact AddSubgroup.zero_mem _
  | succ r ih =>
    rw [Retreat.walk_succ]
    exact AddSubgroup.add_mem _ ih (s.vertical_graded (s.swept_degree X r a))

end Split
end HaefligerThurston.Wall
