import FullSlotRoomSum

/-!
# Chamber-by-chamber representatives in a single strip direction

Every projected class is a finite sum of evaluations of actual
simultaneous cycles, each confined to one fixed chamber at all slots.
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Stage
open Smooth AffinePlot
open scoped Classical
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Placement.Linear (Model Binary ordinary)
open Placement.Linear.Model
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n p : ℕ}
  (X : Stage ι I) (a : Weight I) (u : X.allowed)

def roomSpan (c : Key X.tag) (n : ℕ) : AddSubgroup (X.chains a) :=
  AddSubgroup.closure {z | ∃ x : X.Entry a n, (X.directionTest a u).active.fits x ∧
    (∀ i, FiniteSlot.Inner (X.room.cell c) (x.slot i)) ∧ z = red (M:=X.modelOf a) x}

lemma roomSpan_le (c : Key X.tag) (n : ℕ) :
    X.roomSpan a u c n ≤ (X.directionSource a u).fit n := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨x,hx,_,rfl⟩
  exact (X.directionTest a u).source_red hx

abbrev insertInside := (X.directionTest a u).active.inclusion

lemma roomSpan_mem (c : Key X.tag) {z : (X.insideModel a u).A}
    (h : z ∈ (X.insideModel a u).grade n) :
    (X.insertInside a u).linear ((X.onRoom a u c).linear z) ∈ X.roomSpan a u c n := by
  apply Refinement.map_of_span
    (f:=(X.insertInside a u).linear.comp (X.onRoom a u c).linear) _ h
  rintro _ ⟨x,rfl⟩
  rw [AddMonoidHom.comp_apply,Map.linear_red,Map.linear_red]
  let y := (X.onRoom a u c).f x
  exact AddSubgroup.subset_closure ⟨y.val,y.property,X.onRoom_inside a u c x,rfl⟩

lemma room_simultaneous (hp : 0 < p) (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p)
    {z : X.chains a} (hz : z ∈ (X.directionSource a u).C.cycles p) :
    ∃ y : Key X.tag → X.chains a,
      (∀ c, y c ∈ (X.directionSource a u).C.cycles p ∧ y c ∈ X.roomSpan a u c p) ∧
      z - ∑ c, y c ∈ (X.directionSource a u).C.bounds p := by
  cases p with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hp)
  | succ p =>
    let T := X.directionTest a u
    let F := T.active.inclusion
    obtain ⟨v,hv,rfl⟩ := T.source_image.mp hz.1
    have hd : (X.insideModel a u).d v = 0 := by
      apply T.active_inj
      rw [← Map.commute,map_zero]
      exact hz.2
    have hc : v ∈ (X.insideModel a u).complex.cycles (p+1) := ⟨hv,hd⟩
    obtain ⟨w,hw,he⟩ := X.room_sum a u (T.active_lower (X.direction_low a u hp low e)) hc
    refine ⟨fun c => F.linear ((X.onRoom a u c).linear v),?_,?_⟩
    · intro c
      have h := X.roomSpan_mem a u c hv
      exact ⟨⟨X.roomSpan_le a u c _ h,
        (F.chain.onCycles _ ((X.onRoom a u c).chain.onCycles _ hc)).2⟩,h⟩
    refine ⟨F.linear w,T.source_image.mpr ⟨w,hw,rfl⟩,?_⟩
    change (X.modelOf a).d (F.linear w) = F.linear v - _
    change (X.insideModel a u).d w = _ at he
    rw [F.commute,he,map_sub,map_sum]

theorem room_cycles (hp : 0 < p) (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p)
    {z : I → (FiniteSlot.model (Space ι)).A}
    (hz : z ∈ (X.directionSlots a u).Q.cycles p) :
    ∃ y : Key X.tag → X.chains a,
      (∀ c, y c ∈ (X.directionSource a u).C.cycles p ∧ y c ∈ X.roomSpan a u c p ∧
        (X.full a).evaluate (y c) ∈ (X.directionSlots a u).Q.cycles p) ∧
      z - ∑ c, (X.full a).evaluate (y c) ∈ (X.directionSlots a u).Q.bounds p := by
  obtain ⟨x,hx,rfl⟩ := (X.directionSlots a u).lift_cycle _ hz
  obtain ⟨y,hy,hb⟩ := X.room_simultaneous a u hp low e hx
  refine ⟨y,fun c => ⟨(hy c).1,(hy c).2,(X.directionSlots a u).project.onCycles _ (hy c).1⟩,?_⟩
  have h := (X.directionSlots a u).project.onBounds p hb
  change (X.full a).evaluate (x-∑ c, y c) ∈ _ at h
  rwa [map_sub,map_sum] at h

theorem room_classes (hp : 0 < p) (low : Family.Low I (Free ({X.index}:Set ι)) p)
    (e : Basis.AcyclicBelow (ordinary (Space ι)).complex p) (z : (X.directionSlots a u).Q.H p) :
    ∃ y : Key X.tag → (X.directionSource a u).C.cycles p,
      (∀ c, (y c).val ∈ X.roomSpan a u c p) ∧
      ∑ c, (X.directionSlots a u).project.map p
        ((X.directionSource a u).C.cls p (y c)) = z := by
  obtain ⟨w,rfl⟩ := (X.directionSlots a u).Q.cls_surj _ z
  obtain ⟨v,hv,hb⟩ := X.room_cycles a u hp low e w.property
  refine ⟨fun c => ⟨v c,(hv c).1⟩,fun c => (hv c).2.1,?_⟩
  change ∑ c, (X.directionSlots a u).Q.cls p ⟨(X.full a).evaluate (v c),(hv c).2.2⟩ =
    (X.directionSlots a u).Q.cls p w
  rw [← map_sum]
  symm
  apply ((X.directionSlots a u).Q.cls_eq _ _ _).mpr
  change w.val - ((X.directionSlots a u).Q.cycles p).subtype
    (∑ c, ⟨(X.full a).evaluate (v c),(hv c).2.2⟩) ∈ _
  rw [map_sum]
  exact hb

end HaefligerThurston.Fourier.Vertical.Stage
