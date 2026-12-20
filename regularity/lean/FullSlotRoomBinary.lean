import FullSlotRoomActive

/-!
# A chamber and its complement give a simplicial binary splitting
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Stage
open Smooth AffinePlot
open scoped Classical
open ThinArray Slot Slot.Boxes Assembly
open Placement.Linear (Model Binary)
open Placement.Linear.Model
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n m : ℕ}
  (X : Stage ι I) (a : Weight I) (u : X.allowed) (c : Key X.tag)

lemma roomMix_self (x : X.Inside a u n) : X.roomMix a u c x x = x := by
  apply Subtype.ext
  apply FiniteSlot.Full.Entry.ext
  intro i
  apply FiniteSlot.Plot.ext
  intro t
  apply Equiv.ext
  intro z
  by_cases e : z ∈ X.room.cell c
  · exact X.roomMix_in a u c _ _ i t e
  exact X.roomMix_out a u c _ _ i t e

lemma roomMix_pull (x y : X.Inside a u n) (f : Fin (m+1) → Fin (n+1)) :
    (X.insideModel a u).pull (X.roomMix a u c x y) f =
      X.roomMix a u c ((X.insideModel a u).pull x f) ((X.insideModel a u).pull y f) := by
  apply Subtype.ext
  apply FiniteSlot.Full.Entry.ext
  intro i
  change ((X.roomMix a u c x y).val.slot i).pull (corner ∘ f) =
    (X.roomMix a u c _ _).val.slot i
  rw [roomMix_slot,roomMix_slot]
  let hx := X.room.gap c (X.inside_label a u x i)
  let hy := X.room.gap c (X.inside_label a u y i)
  let ho := X.room.opened c
  change (FiniteSlot.join (hx.first ho) (hy.second ho)).pull _ = _
  rw [FiniteSlot.join_pull (hx.inner ho) (hy.outer ho),← hx.first_pull,← hy.second_pull]
  rfl

def roomBinary : Binary (X.insideModel a u) (X.insideModel a u) (X.insideModel a u) where
  mix := {
    pair := X.roomMix a u c
    based _ := X.roomMix_self a u c _
    natural x y f := X.roomMix_pull a u c x y f }
  first := Placement.Linear.identity _
  second := Placement.Linear.identity _
  reconstruct x := X.roomMix_self a u c x

abbrev onRoom := (X.roomBinary a u c).left
abbrev offRoom := (X.roomBinary a u c).right

lemma onRoom_inside (x : X.Inside a u n) (i : I) :
    FiniteSlot.Inner (X.room.cell c) (((X.onRoom a u c).f x).val.slot i) := by
  change FiniteSlot.Inner _ ((X.roomMix a u c x _).val.slot i)
  rw [roomMix_slot]
  exact X.room.mix_base c (X.inside_label a u x i)

lemma onRoom_in (x : X.Inside a u n) (i : I) (t : Point n) {z : Space ι}
    (h : z ∈ X.room.cell c) :
    (((X.onRoom a u c).f x).val.slot i).val t z = (x.val.slot i).val t z :=
  X.roomMix_in a u c _ _ _ _ h

lemma onRoom_out (x : X.Inside a u n) (i : I) (t : Point n) {z : Space ι}
    (h : z ∉ X.room.cell c) : (((X.onRoom a u c).f x).val.slot i).val t z = z :=
  (X.onRoom_inside a u c x i).outer t z h

lemma offRoom_in (x : X.Inside a u n) (i : I) (t : Point n) {z : Space ι}
    (h : z ∈ X.room.cell c) : (((X.offRoom a u c).f x).val.slot i).val t z = z :=
  X.roomMix_in a u c _ _ _ _ h

lemma offRoom_out (x : X.Inside a u n) (i : I) (t : Point n) {z : Space ι}
    (h : z ∉ X.room.cell c) :
    (((X.offRoom a u c).f x).val.slot i).val t z = (x.val.slot i).val t z :=
  X.roomMix_out a u c _ _ _ _ h

lemma on_off (d : Key X.tag) (h : d ≠ c) (x : X.Inside a u n) :
    (X.onRoom a u d).f ((X.offRoom a u c).f x) = (X.onRoom a u d).f x := by
  apply Subtype.ext
  apply FiniteSlot.Full.Entry.ext
  intro i
  apply FiniteSlot.Plot.ext
  intro t
  apply Equiv.ext
  intro z
  by_cases e : z ∈ X.room.cell d
  · rw [X.onRoom_in _ _ _ _ _ _ e,X.onRoom_in _ _ _ _ _ _ e]
    exact X.offRoom_out _ _ _ _ _ _ (Set.disjoint_left.mp (X.room.separate d c h) e)
  rw [X.onRoom_out _ _ _ _ _ _ e,X.onRoom_out _ _ _ _ _ _ e]

lemma on_off_linear (d : Key X.tag) (h : d ≠ c) (z : (X.insideModel a u).A) :
    (X.onRoom a u d).linear ((X.offRoom a u c).linear z) = (X.onRoom a u d).linear z := by
  apply on_gen (f:=(X.onRoom a u d).linear.comp (X.offRoom a u c).linear)
  intro k x
  rw [AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,Map.linear_gen,X.on_off _ _ _ d h]

end HaefligerThurston.Fourier.Vertical.Stage
