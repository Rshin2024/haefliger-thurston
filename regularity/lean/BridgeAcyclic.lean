import BridgePinGrade

/-! Translate any contraction of an acyclic matrix to a chosen vertex. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}


structure Acyclic (Y : Matrix (shape G) l) where
  op : Col J G →+ Col J G
  degree : ∀ {n y}, y ∈ graded (shape G) l n → op y ∈ graded (shape G) l (n+1)
  eqn : ∀ y, Y.d (op y) + op (Y.d y) = y

def localData {a : Mark Y} (A : Contraction a) : Acyclic (coneMatrix a) where
  op := H A
  degree := H_grade A
  eqn := H_contract A

namespace Acyclic
variable (L : Acyclic Y)
open Coords

lemma shift_all (Y : Matrix (shape G) l) (g : G) (y : Col J G) :
    Y.d (shift g y) = shift g (Y.d y) := by
  apply sub_eq_zero.mp
  change y ∈ (Y.d.comp (shift g) - (shift g).comp Y.d).ker
  apply graded_all (h:=l)
  intro n z hz
  exact sub_eq_zero.mpr (shift_chain Y _ hz)

def moveTo (g : G) := (shift g).comp (L.op.comp (shift g⁻¹))

lemma move_eq (g : G) (y : Col J G) : L.moveTo g y =
    shift g (L.op (shift g⁻¹ y)) := rfl

lemma move_degree (g : G) (u : y ∈ graded (shape G) l n) :
    L.moveTo g y ∈ graded (shape G) l (n+1) :=
  shift_grade _ (L.degree (shift_grade _ u))

lemma move_contract (g : G) (y : Col J G) :
    Y.d (L.moveTo g y) + L.moveTo g (Y.d y) = y := by
  rw [move_eq,move_eq,shift_all,←shift_all Y g⁻¹,←map_add,L.eqn,shifts _ (inv_mul_cancel _)]

end Acyclic
end HaefligerThurston.Wall.Tuples.Bridge
