import FullSlotRoomCut

/-!
# Splicing compact simultaneous entries by one chamber
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Stage
open Filter Set Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Graph Graph.Color

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ}
  (X : Stage ι I) (a : Weight I) (u : X.allowed) (c : Key X.tag)

abbrev insideModel := (X.directionTest a u).active.model
abbrev Inside (n : ℕ) := (X.insideModel a u).obj n

lemma inside_label (x : X.Inside a u n) (i : I) :
    FiniteSlot.Inner X.room.total (x.val.slot i) := ((X.direction_iff a u _).mp x.property).2 _

def mixedSlots (x y : X.Inside a u n) (i : I) :=
  X.room.mix c (X.inside_label a u x i) (X.inside_label a u y i)

lemma mixed_actual (x y : X.Inside a u n) (i : I) (t : Point n) (z : Ports X.tag) :
    X.actual (X.mixedSlots a u c x y) i t z =
      if (frame X.tag).symm z ∈ X.room.cell c then X.actual x.val.slot i t z
      else X.actual y.val.slot i t z := by
  by_cases h : (frame X.tag).symm z ∈ X.room.cell c
  · rw [ite_eq_left h]
    exact congrArg (frame X.tag) (X.room.mix_in c _ _ t h)
  rw [ite_eq_right h]
  exact congrArg (frame X.tag) (X.room.mix_out c _ _ t h)

lemma mixed_data (x y : X.Inside a u n) : X.activeData a u (X.mixedSlots a u c x y) := by
  obtain ⟨_,v,hv,r,hr,hx⟩ := X.data a u x.property
  obtain ⟨_,w,hw,s,hs,hy⟩ := X.data a u y.property
  let R := max r s
  let L := (X.stratum a u).area
  let q := v.meet w
  have hR : 0 ≤ R := hr.trans (le_max_left ..)
  have eq : ∀ᶠ i in cofinite, ∀ t, ∀ z ∉ L.zone q R i,
      X.actual x.val.slot i t z = z ∧ X.actual y.val.slot i t z = z := by
    filter_upwards [hx,hy] with i hi hj
    exact fun t z hz => ⟨hi t z (fun h => hz (L.grow (v.left w) hr (le_max_left ..) i h)),
      hj t z (fun h => hz (L.grow (v.right w) hs (le_max_right ..) i h))⟩
  obtain ⟨χ,hχ,he⟩ := X.chamber_choose a u c q hR
  refine ⟨fun i => X.room.mix_inner c _ _,q,?_,R,hR,?_⟩
  · apply (X.chamber_extend a hχ (hv.relax (v.left w)) (hw.relax (v.right w))).congr
    filter_upwards [eq,he] with i hi hk
    funext t z
    rw [X.mixed_actual]
    by_cases hz : z ∈ L.zone q R i
    · rw [hk z hz]
      split <;> simp
    rw [(hi t z hz).1,(hi t z hz).2]
    simp
  filter_upwards [eq] with i hi
  intro t z hz
  rw [X.mixed_actual,(hi t z hz).1,(hi t z hz).2,ite_self]

def roomMix (x y : X.Inside a u n) : X.Inside a u n :=
  ⟨_,(X.entry a u (X.mixed_data a u c x y)).choose_spec.1⟩

lemma roomMix_slot (x y : X.Inside a u n) :
    (X.roomMix a u c x y).val.slot = X.mixedSlots a u c x y :=
  (X.entry a u (X.mixed_data a u c x y)).choose_spec.2

lemma roomMix_in (x y : X.Inside a u n) (i : I) (t : Point n) {z : Space ι}
    (h : z ∈ X.room.cell c) :
    ((X.roomMix a u c x y).val.slot i).val t z = (x.val.slot i).val t z := by
  rw [roomMix_slot]
  exact X.room.mix_in c _ _ t h

lemma roomMix_out (x y : X.Inside a u n) (i : I) (t : Point n) {z : Space ι}
    (h : z ∉ X.room.cell c) :
    ((X.roomMix a u c x y).val.slot i).val t z = (y.val.slot i).val t z := by
  rw [roomMix_slot]
  exact X.room.mix_out c _ _ t h

end HaefligerThurston.Fourier.Vertical.Stage
