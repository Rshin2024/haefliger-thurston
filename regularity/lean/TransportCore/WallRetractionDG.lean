import TransportCore.WallRetreatDG

/-! Termination after at most q+1 steps on chains of degree q. -/
noncomputable section
namespace FiniteOrderTools.Wall.Tuples
open FiniteOrderTools.Refinement.Tuples
variable {F G I : Type} [Monoid F] [Monoid G] {h : I → ℕ}

variable {P : Price} {k j n r p : ℕ}

open Finsupp FiniteOrderTools.Refinement
variable {v : I →₀ Normal G}
namespace SplitColumns
variable (F : Projector G) (h : I → ℕ) (X : Matrix (shape G) h)

variable (e : restricts h F X)

lemma residual (v : I →₀ Normal G) :
    (move h F X e).q v = reapply F v -
      (extend X.row (vertical F h v) + vertical F h (extend X.row v)) := by
  rw [Retreat.q_value]
  change v - X.d (vertical F h v) - vertical F h (X.d v) = _
  have z : reapply F v = v - (primary (ringData G) h (vertical F h v) +
       vertical F h (primary (ringData G) h v)) := by rw [v_equation,sub_sub_cancel]
  rw [Matrix.d,total,AddMonoidHom.add_apply,AddMonoidHom.add_apply,map_add,z]
  abel

lemma step_image (v : I →₀ Normal G) (a : v ∈ image F I) (r : ℕ) :
    (move h F X e).step r v = v :=
  ((move h F X e).stabilize (n:=0) a (Nat.zero_le r)).1

lemma stop_low (a : v ∈ low (Normal G) h n) :
    (move h F X e).step n v ∈ image F I := by
  induction n generalizing v with
  | zero => rw [low_zero a,map_zero];exact AddSubgroup.zero_mem _
  | succ n ih =>
    rw [Retreat.step_next,residual,map_sub,step_image F h X e _ (r_in F _)]
    exact (image F I).sub_mem (r_in F _)
      (ih (AddSubgroup.add_mem _ (extension_low X.small (v_low F h a))
        (v_low F h (extension_low X.small a))))

theorem stops : (move h F X e).Stops := by
  intro v
  obtain ⟨n,hn⟩ := finite_depth h v
  exact ⟨n,stop_low F h X e hn⟩

theorem stop_grade (a : v ∈ graded (shape G) h n) :
    (move h F X e).step (n+1) v ∈ image F I :=
  stop_low F h X e (depth a)

lemma step_up (a : v ∈ graded (shape G) h n) (r : ℕ) :
    (move h F X e).step r v ∈ graded (shape G) h n := by
  induction r with
  | zero => exact a
  | succ r ih =>
    let z := (move h F X e).step r v
    rw [Retreat.step_succ,Retreat.q_value]
    refine (graded _ _ _).sub_mem ((graded _ _ _).sub_mem ih (X.grade (v_up F h ih))) ?_
    change vertical F h (X.d z) ∈ _
    cases n with
    | zero =>
      rw [Matrix.d,total_bottom X.small ih,map_zero]
      exact AddSubgroup.zero_mem _
    | succ n => exact v_up F h (X.grade ih)

lemma walk_up (a : v ∈ graded (shape G) h n) (r : ℕ) :
    (move h F X e).walk r v ∈ graded (shape G) h (n+1) := by
  induction r with
  | zero => rw [Retreat.walk_zero];exact AddSubgroup.zero_mem _
  | succ r ih =>
    rw [Retreat.walk_succ]
    exact AddSubgroup.add_mem _ ih (v_up F h (step_up F h X e a r))

end SplitColumns
end FiniteOrderTools.Wall.Tuples
