import FourierAgeTrial
/-!
# Charge invariants on all completed triangular stages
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

variable {b' : Mark Y} {A : Contraction b'}
    (localA : R.Local A V p) (hasRoom : R.Room p)
    (oldRows : R.Rows S h (fun _ => false) X.row p 0)
    (oldPay : B.Rows id S h X.row p 0)

include localA hasRoom oldRows oldPay

lemma stages (r : ℕ) :
    B.Rows Prod.fst (joint S (united V)) (ht h (rank l))
      ((localData A).layers X none r) p (Scale.cost p r) := by
  induction r with
  | zero => exact trial localA hasRoom oldPay
  | succ r ih =>
    obtain ⟨a,b⟩ := (localData A).correct X (show rank l none=0 from rfl) r
    have t := adjusted localA hasRoom oldRows oldPay a b (localA.stages hasRoom oldRows r) ih
    intro k i e w d
    rw [Acyclic.next]
    split
    · exact t k i e w d
    · have he : k+Scale.cost p r ≤ k+Scale.cost p (r+1) := by
        rw [Scale.cost];unfold updated;omega
      exact B.weaken he (ih _ _ e w (he.trans d))

theorem charged_bulk :
    B.Rows Prod.fst (joint S (united V)) (ht h (rank l))
      (change X A).bulk.row p (expense p) := by
  intro k i e w d
  have t := stages localA hasRoom oldRows oldPay (p+1) k i e w d
  have h' := (localData A).stable X (j:=none) (a:=i)
    (Nat.lt_succ_self _) (Nat.succ_le_succ e)
  rw [h'] at t
  exact t

theorem solve_bound {w : Col (I × Option J) G}
    (u : R.Big S V h l k n w) (e : n < p) (t : m ≤ p+1)
    (ch : w ∈ B.allowed Prod.fst s k) (d : k+solvePrice p≤D) :
    (localData A).primitive X (j:=none) rfl m w ∈ B.allowed Prod.fst s (k+solvePrice p) := by
  have h₀ := Nat.add_le_add_left
    (Nat.mul_le_mul_left (advance (correctionCost p) (expense p)+1) t) k
  exact B.weaken h₀ (repair (localA.sweep hasRoom) (localA.bulk_rows hasRoom oldRows)
    hasRoom (change X A).bulk.small (charged_bulk localA hasRoom oldRows oldPay)
    u e ch (h₀.trans d))

end Rule
end HaefligerThurston.Fourier.Tower.Age
