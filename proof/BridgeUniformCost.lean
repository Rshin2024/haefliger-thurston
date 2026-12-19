import BridgeAdjustCost

/-! Uniform old-module dependence for the finished extension.
Only the permitted number of iterations is a function of degree. -/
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

variable {X : Matrix (shape G) h} {b' : Mark Y} {A : Contraction b'}
    (lcl : R.Local A V p) (room : R.Room p)
    (prior : R.Rows S h (fun _ => false) X.row p 0)


def cost (p : ℕ) : ℕ → ℕ
  | 0 => correctionCost p
  | r+1 => updated p (cost p r)

def expense (p : ℕ) := cost p (p+1)
def solvePrice (p : ℕ) := (advance (correctionCost p) (expense p)+1) * (p+1)

namespace Local
include lcl room prior

lemma stages (r : ℕ) :
    R.prescription S V h l ((localData A).layers X none r) p (cost p r) := by
  induction r with
  | zero => exact lcl.trial room prior
  | succ r ih =>
    obtain ⟨a,b⟩ := (localData A).correct X (show rank l none=0 from rfl) r
    have t := lcl.adjusted room prior a b ih
    intro k i e w
    rw [Acyclic.next,cost]
    split
    · exact t k i e w
    · exact (ih _ _ e w).inc (by unfold updated;omega)

theorem bulk_rows :
    R.prescription S V h l (change X A).bulk.row p (expense p) := by
  intro k i e w
  have t := lcl.stages room prior (p+1) k i e w
  have h' := (localData A).stable X (j:=none) (a:=i)
    (Nat.lt_succ_self _) (Nat.succ_le_succ e)
  rw [h'] at t
  exact t

theorem solve_bound {w : Col (I × Option J) G}
    (u : R.Big S V h l k n w) (e : n < p) (t : m ≤ p+1) :
    R.Big S V h l (k+solvePrice p) (n+1)
      ((localData A).primitive X (j:=none) rfl m w) := by
  have c := (lcl.sweep room).cost (lcl.bulk_rows room prior) room
    (change X A).bulk.small u e m
  exact c.inc (Nat.add_le_add_left (Nat.mul_le_mul_left _ t) _)

end Local
end Scale
end HaefligerThurston.Wall.Tuples.Bridge
