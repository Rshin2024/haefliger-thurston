import BridgeRowRate

/-! Number of scale increases at successive old heights. It
depends on the number of passes, not on the sizes of the lists. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {m n k p r q v : ℕ} {i : I} {j : J}
     {d f : Bool}

namespace Scale
variable {R : Scale G} {z y : Normal G} {o : Bool}
    {L T : Set G}

variable {x x' : Col I G} {y' : Col J G} {S : Tags I} {V : Tags J}
    {τ : I → Bool} {η : J → Bool}

open Relative
variable {Y : Matrix (shape G) l} {W : Acyclic Y} {w : Col (I × J) G}
    {t s : Pin (I × J) G}

variable {g : I × J → Col (I × J) G}


def advance (r v : ℕ) := 2*r+v+13

lemma moved_eq (k r : ℕ) : moved k r+1 = k+(2*r+7) := by unfold moved;omega

namespace Sweep
variable (vv : Sweep W R V η p r)
    (rows : R.Rows (joint S V) (ht h l) (mixed η) g p v)
    (room : R.Room p) (a : Decreases (ht h l) g)
include vv rows room a

lemma error (w' : R.bulk S V h l η k n w) (t : n < p) :
    R.bulk S V h l η (k+advance r v) n (W.left h g w) := by
  have f := vv.bound w' t.le
  rw [moved_eq] at f
  have s := rows.many_d a f room t
  rw [Acyclic.left,run]
  exact ((batch.inc w' (by omega)).sub s).inc (by unfold advance;omega)

lemma cost (w' : R.bulk S V h l η k n w) (t : n < p) (m : ℕ) :
    R.bulk S V h l η (k+(advance r v+1)*m) (n+1) (W.repair h g m w) := by
  induction m generalizing w k with
  | zero => exact Terms.empty
  | succ m ih =>
    have f := vv.bound w' t.le
    rw [moved_eq] at f
    have b := ih (vv.error rows room a w' t)
    have eq : k+(advance r v+1)*(m+1)=k+advance r v+(advance r v+1)*m+1 := by
      rw [Nat.mul_succ];omega
    have e : k+(2*r+7) ≤ k+advance r v+(advance r v+1)*m := by
      exact (Nat.add_le_add_left (by unfold advance;omega : 2*r+7 ≤ advance r v) _).trans
        (Nat.le_add_right _ _)
    rw [eq,Acyclic.repair_succ]
    exact (f.inc e).add b

end Sweep
end Scale
end HaefligerThurston.Wall.Tuples.Bridge
