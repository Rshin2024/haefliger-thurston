import FourierAgeSweep
/-!
# Charges through the repeated descending repair
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Age
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Bridge.Scale
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative

variable {G I J : Type} [Group G] {R : Scale G} {D k l₀ n m p r v : ℕ}
  {s t i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I G} {y : Col J G} {w : Col (I × J) G} {a : G} {U : Set G}
  {S : Tags I} {V : Tags J} {τ : I → Bool} {η : J → Bool}
  {X : Matrix (shape G) h} {Y : Matrix (shape G) l} {W : Acyclic Y}
  {g : I × J → Col (I × J) G} {u : Pin (I × J) G}

namespace Rule
variable {B : Rule R I D}

variable (vv : Sweep W R V η p r)
  (rows : R.Rows (joint S V) (ht h l) (mixed η) g p v)
  (room : R.Room p) (dec : Decreases (ht h l) g)
  (pay : B.Rows Prod.fst (joint S V) (ht h l) g p v)

include vv pay in
lemma error (u : R.bulk S V h l η k n w) (e : n<p)
    (ch : w ∈ B.allowed Prod.fst s k) (d : k+advance r v≤D) :
    W.left h g w ∈ B.allowed Prod.fst s (k+advance r v) := by
  have h₀ : moved k r+1+v+3 ≤ k+advance r v := by unfold moved advance;omega
  have b := vv.bound u e.le
  have c := sweep vv u e.le ch (by omega)
  have f := pay.differential b c e (h₀.trans d)
  rw [Acyclic.left,run]
  exact AddSubgroup.sub_mem _ (B.weaken (Nat.le_add_right _ _) ch) (B.weaken h₀ f)

include vv rows room dec pay in
theorem repair (u : R.bulk S V h l η k n w) (e : n<p)
    (ch : w ∈ B.allowed Prod.fst s k) (d : k+(advance r v+1)*m≤D) :
    W.repair h g m w ∈ B.allowed Prod.fst s (k+(advance r v+1)*m) := by
  induction m generalizing w k with
  | zero => exact AddSubgroup.zero_mem _
  | succ m ih =>
    have eq : k+(advance r v+1)*(m+1)=k+advance r v+(advance r v+1)*m+1 := by
      rw [Nat.mul_succ];omega
    have hv := error vv pay u e ch (by omega)
    have f := ih (vv.error rows room dec u e) hv (by omega)
    have h₀ : moved k r+1 ≤ k+(advance r v+1)*(m+1) := by
      have he : moved k r+1 ≤ k+advance r v := by unfold advance moved;omega
      omega
    have h₁ := sweep vv u e.le ch (h₀.trans d)
    rw [Acyclic.repair_succ]
    exact AddSubgroup.add_mem _ (B.weaken h₀ h₁)
      (B.weaken (by omega : k+advance r v+(advance r v+1)*m≤_) f)

end Rule
end HaefligerThurston.Fourier.Tower.Age
