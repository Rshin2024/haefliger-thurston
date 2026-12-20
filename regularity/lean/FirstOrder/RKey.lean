import TransportCore.PathsPosRow

/-! The horizontal cells of the positional lift. A true tag denotes the
interval from level i+1 back to level i, and a false tag denotes a vertex. -/
noncomputable section
namespace HTFirst.R
open FiniteOrderTools FiniteOrderTools.Paths
open Refinement.Tuples Finsupp
open scoped Classical

abbrev Addr := ℕ × ℕ

structure Key where
  i : ℕ
  l : List Addr
  h : Bool
  deriving DecidableEq

instance : Countable Key :=
  Function.Injective.countable (f := fun a : Key => (a.i,a.l,a.h))
    (by rintro ⟨i,l,h⟩ ⟨j,m,k⟩ e; simpa using e)

def origin : Key := ⟨0, [(0,0)], false⟩

def Key.deg (a : Key) := a.l.length - 1 + a.h.toNat

def loc (i : ℕ) (h : Bool) : List Addr ↪ Key where
  toFun l := ⟨i,l,h⟩
  inj' := fun _ _ e => congrArg Key.l e

def del (l : List Addr) : List Addr →₀ ℤ := (Pos.attach (1:ℤ) (faces l)).erase []

def Key.hor (a : Key) : Key →₀ ℤ := (del a.l).embDomain (loc a.i a.h)

def Key.tim (a : Key) : Key →₀ ℤ :=
  if a.h = true ∧ a.l ≠ [] then
    (-1 : ℤ)^(a.l.length-1) •
      (single ⟨a.i,a.l,false⟩ 1 - single ⟨a.i+1,a.l,false⟩ 1)
  else 0

def Key.bd (a : Key) : Key →₀ ℤ := a.hor + a.tim

def Key.under (a b : Key) : Prop :=
  b.l ≠ [] ∧ b.l.Sublist a.l ∧
    ((a.i = b.i ∧ a.h = b.h) ∨
     (a.h = true ∧ b.h = false ∧ (b.i = a.i ∨ b.i = a.i + 1)))

end HTFirst.R
