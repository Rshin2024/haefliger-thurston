import BridgeCenters

/-! A primitive obtained by choosing a fresh set of centers at each
old height. The operator is only applied to individual cycles. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

namespace Acyclic
variable (L : Acyclic Y)

variable {g : I × J → Col (I × J) G}


def left (h : I → ℕ) (g : I × J → Col (I × J) G) (x : Col (I × J) G) :=
  x - run h l g (L.basedAt h x x)

def repair (h : I → ℕ) (g : I × J → Col (I × J) G) : ℕ → Col (I × J) G → Col (I × J) G
  | 0 => fun _ => 0
  | m+1 => fun x => L.basedAt h x x + repair h g m (L.left h g x)

lemma repair_succ (h : I → ℕ) (g : I × J → Col (I × J) G) (z : Col (I × J) G) (m : ℕ) :
    L.repair h g (m+1) z = L.basedAt h z z + L.repair h g m (L.left h g z) := rfl

lemma repair_zero (h : I → ℕ) (g : I × J → Col (I × J) G) (m : ℕ) :
    L.repair h g m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [repair_succ,left,map_zero,map_zero,sub_zero,ih,zero_add]

lemma repair_grade (dg : Decreases (ht h l) g) (wg : Weights (shape G) (ht h l) g)
    (a : z ∈ graded (shape G) (ht h l) n) (r : ℕ) :
    L.repair h g r z ∈ graded (shape G) (ht h l) (n+1) := by
  induction r generalizing z with
  | zero => exact AddSubgroup.zero_mem _
  | succ r ih =>
    rw [repair_succ,left]
    have u := L.based_grade z a
    exact AddSubgroup.add_mem _ u (ih (AddSubgroup.sub_mem _ a (total_graded dg wg u)))

lemma repair_old (p : Below h Y g) (a : z ∈ low (Normal G) (old h) n) (r : ℕ) :
    L.repair h g r z ∈ low (Normal G) (old h) n := by
  induction r generalizing z with
  | zero => exact AddSubgroup.zero_mem _
  | succ r ih =>
    rw [repair_succ,left]
    have u := L.based_old z a
    exact AddSubgroup.add_mem _ u (ih (AddSubgroup.sub_mem _ a (run_old p u)))

lemma descend (t : Below h Y g) (a : z ∈ low (Normal G) (old h) (m+1))
    (d : run h l g z = 0) : L.left h g z ∈ low (Normal G) (old h) m := by
  have y := prior_run t a
  rw [d,zero_sub] at y
  have u := prior_run t (L.based_old z a)
  have e : L.left h g z = L.basedAt h z (d0 h Y z) -
      (run h l g (L.basedAt h z z) - d0 h Y (L.basedAt h z z)) := by
    rw [left,eq_sub_of_add_eq (L.mixed h z)];abel
  rw [e]
  exact AddSubgroup.sub_mem _ (L.based_old z ((low _ _ _).neg_mem_iff.mp y)) u

end Acyclic
end HaefligerThurston.Wall.Tuples.Bridge
