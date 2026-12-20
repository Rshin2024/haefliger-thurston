import FirstOrder.RKey
import TransportCore.PathsPosJoint
import FirstOrder.PMatrix

/-! Coefficients of a positioned time telescope, indexed by horizontal cells. -/
noncomputable section
namespace HTFirst.R
open FiniteOrderTools.Paths

abbrev Fam (G : Type) [AddCommGroup G] := ℕ → Pos.Row Addr (ℕ →₀ G × G)

variable {G : Type} [AddCommGroup G]

def readPair (b : Bool) (x : G × G) : G := if b then x.2 else x.1
def entry (y : Fam G) (a : Key) : G := readPair a.h (y a.i a.l a.i)
def level (y : Fam G) (j : ℕ) (a : Key) : G :=
  if a.deg = j then entry y a else 0
def Live (y : Fam G) (b : Key) : Prop :=
  ∃ a : Key, y a.i a.l ≠ 0 ∧ a.under b

open scoped Classical in
def row (y : Fam G) (a : Key) : Key →₀ ℤ :=
  if Live y a then a.bd else 0

theorem live_of_entry {y : Fam G} {a : Key} (hl : a.l ≠ []) (h : entry y a ≠ 0) :
    Live y a := by
  refine ⟨a, ?_, hl, List.Sublist.refl _, Or.inl ⟨rfl, rfl⟩⟩
  intro he
  simp [entry, readPair, he] at h

end HTFirst.R
