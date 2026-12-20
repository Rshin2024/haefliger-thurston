import BridgeRepair

/-! The old-height solver is valid on every closed element of
the partially constructed cone in the preceding total degrees. -/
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


structure Valid (Y : Matrix (shape G) l) (h : I → ℕ) (g : I × J → Col (I × J) G) (r : ℕ) :
    Prop where
  dec : Decreases (ht h l) g
  wt : Weights (shape G) (ht h l) g
  prior : Below h Y g
  sq : Flat (ringData G) (ht h l) g r

variable (u : Valid Y h g r)
include u

theorem fill (a : z ∈ graded (shape G) (ht h l) n) (e : n+1 < r)
    (v : z ∈ low (Normal G) (old h) m) (w : run h l g z = 0) :
    run h l g (L.repair h g m z) = z := by
  induction m generalizing z with
  | zero => rw [low_zero v,repair_zero,map_zero]
  | succ m ih =>
    have c := L.descend u.prior v w
    have h' := L.based_grade z a
    have t : L.left h g z ∈ graded (shape G) (ht h l) n := by
      rw [left];exact AddSubgroup.sub_mem _ a (total_graded u.dec u.wt h')
    have sq : run h l g (run h l g (L.basedAt h z z)) = 0 :=
      total_sq u.dec u.wt u.sq (low_mono e (depth h'))
    have y : run h l g (L.left h g z) = 0 := by rw [left,map_sub,sq,w,sub_zero]
    rw [repair_succ,map_add,ih t c y,left,add_sub_cancel]

end Acyclic
end HaefligerThurston.Wall.Tuples.Bridge
