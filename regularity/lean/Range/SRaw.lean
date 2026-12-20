import Range.Address
import FiniteDirect.AffinePlotList

/-! # Tagged cube and prism templates in the augmented tuple complex -/
noncomputable section
namespace HTRange.S
open FiniteOrderTools.Refinement.Tuples
open scoped Classical

variable {p B : ℕ} {X : Type}

def coeff (v : List X) : Raw X →+ ℤ :=
  FreeAbelianGroup.lift (fun w => if w = v then 1 else 0)

@[simp] theorem coeff_word (v w : List X) : coeff v (word w) = if w = v then 1 else 0 :=
  FreeAbelianGroup.lift_apply_of _ _

def Outside (B : ℕ) (v : List (Addr p)) : Prop :=
  ∃ i e, e ≤ 1 ∧ ∀ a ∈ v, a.2 i = e * B^a.1

def ins (B : ℕ) (i : Fin (p+1)) (e : ℕ) (a : Addr p) : Addr (p+1) :=
  (a.1, Fin.insertNth i (e * B^a.1) a.2)

def side (B p : ℕ) : Raw (Addr p) →+ Raw (Addr (p+1)) where
  toFun z := ∑ i : Fin (p+1), (-1:ℤ)^i.val •
    (reindex (ins B i 1) z - reindex (ins B i 0) z)
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add, add_sub_add_comm, smul_add, Finset.sum_add_distrib]

theorem side_apply (B p : ℕ) (z : Raw (Addr p)) :
    side B p z = ∑ i : Fin (p+1), (-1:ℤ)^i.val •
      (reindex (ins B i 1) z - reindex (ins B i 0) z) := rfl


def origin (m : ℕ) (x : Fin p → Fin (B^m)) : Addr p := (m, fun i => (x i).val)

def tile (B m p : ℕ) : Raw (Addr p) →+ Raw (Addr p) where
  toFun z := ∑ x : Fin p → Fin (B^m), reindex (join B (origin m x)) z
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Finset.sum_add_distrib]

theorem tile_apply (B m p : ℕ) (z : Raw (Addr p)) :
    tile B m p z = ∑ x : Fin p → Fin (B^m), reindex (join B (origin m x)) z := rfl

theorem boundary_tile (B m p : ℕ) (z : Raw (Addr p)) :
    boundary _ (tile B m p z) = tile B m p (boundary _ z) := by
  simp only [tile_apply,map_sum,reindex_boundary]

def Q (B : ℕ) : ∀ p : ℕ, Raw (Addr p)
  | 0 => word [0]
  | p+1 => prepend 0 (side B p (Q B p))

def W (B : ℕ) : ∀ p : ℕ, Raw (Addr p)
  | 0 => prepend 0 (Q B 0 - tile B 1 0 (Q B 0))
  | p+1 => prepend 0 (Q B (p+1) - tile B 1 (p+1) (Q B (p+1)) - side B p (W B p))

end HTRange.S

