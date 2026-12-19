import FullSlotPacketLane
import FourierVerticalPreserve
import FourierVerticalObserved

/-!
# The shuffle action preserves the signed projected vertical domain
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Actor
open Filter Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open ThinArray Slot Slot.Boxes Assembly
open Graph Graph.Color Paths
open Refinement.Tuples
open Placement.Linear (draw draw_empty draw_target by_words)
open Placement.Linear.Model (gen on_gen extend_gen)
open FiniteSlot (Test)
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n m r k : ℕ}
  {X Y : Stage ι I} {a : Weight I} (u : Actor a X Y r)

def along := Assembly.coord u.follow

def shared (x : X.Entry a n) : Raw (Site r n) →+ Y.chains a :=
  draw (fun _ v => gen (M:=Y.modelOf a) (u.act x (corner ∘ (Prod.fst ∘ v))
    (corner ∘ (Prod.snd ∘ v))))

def sharedRaw : X.chains a →+ Y.chains a :=
  Placement.Linear.Model.extend (M:=X.modelOf a) (fun n x =>
    u.shared x (Refinement.Tuples.shuffle (Graph.whole r) (Graph.whole n)))

def sharedSigned : X.chains a →+ Y.chains a :=
  (_root_.HaefligerThurston.Vertical.project (Y.modelOf a)).comp u.sharedRaw

lemma shared_gen (x : X.Entry a n) :
    u.sharedRaw (gen (M:=X.modelOf a) x) =
      u.shared x (Refinement.Tuples.shuffle (Graph.whole r) (Graph.whole n)) := extend_gen _ _

lemma shared_slot (x : X.Entry a n) (i : I) (z : Raw (Site r n)) :
    ((Y.full a).atSlot i).linear (u.shared x z) = u.drawPairs i (x.allowed i) z := by
  rw [shared,draw_target]
  unfold drawPairs
  congr 2

lemma along_evaluation (z : X.chains a) :
    (Y.full a).evaluate (u.sharedSigned z) = u.along ((X.full a).evaluate z) := by
  funext i
  change ((Y.full a).atSlot i).linear (u.sharedSigned z) =
    u.follow i (((X.full a).atSlot i).linear z)
  rw [sharedSigned,AddMonoidHom.comp_apply,_root_.HaefligerThurston.Vertical.project,
    _root_.HaefligerThurston.Vertical.norm.natural_map]
  apply congrArg (_root_.HaefligerThurston.Vertical.project (Slot.Develop.localModel ι))
  apply on_gen (f:=((Y.full a).atSlot i).linear.comp u.sharedRaw)
    (g:=(u.rawFollow i).comp ((X.full a).atSlot i).linear)
  intro l x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,u.shared_gen,u.shared_slot,
    Placement.Linear.Model.Map.linear_gen]
  exact (u.rawFollow_gen i (x.allowed i)).symm

lemma preserve {P : Test (X.full a).action} {Q : Test (Y.full a).action}
    (h : ∀ x y : X.Entry a n, P.same x y →
      ∀ v : Fin (r+n+1) → Point r, ∀ w : Fin (r+n+1) → Point n, Q.same (u.act x v w) (u.act y v w))
    {z : X.chains a} (hz : z ∈ P.ker n) : u.sharedRaw z ∈ Q.ker (r+n) := by
  apply Refinement.map_of_span _ hz
  rintro _ ⟨x,y,hxy,rfl⟩
  rw [map_sub,u.shared_gen,u.shared_gen]
  apply map_words (f:=u.shared x - u.shared y) _ (shuffle_words _ _)
  intro l hl
  have he : l.length = r+n+1 := by
    have hh := hl.length
    rw [Graph.whole,Graph.whole,Diagram.whole,Diagram.whole,List.length_ofFn,
      List.length_ofFn] at hh
    omega
  obtain ⟨v,rfl⟩ := Stairs.vector_of_length l he
  rw [AddMonoidHom.sub_apply,shared,shared,Placement.Linear.draw_vector,
    Placement.Linear.draw_vector]
  exact FiniteSlot.pair_gen (M:=Y.modelOf a) (R:=Q.same) (h x y hxy _ _)

lemma simultaneous {z : X.chains a} (hz : z ∈ (X.full a).tests.observed.fit n) :
    u.sharedSigned z ∈ (_root_.HaefligerThurston.Vertical.normalized (Y.full a).tests).fit (r+n) := by
  apply _root_.HaefligerThurston.Vertical.projected
  refine ⟨u.preserve (P:=(X.full a).tests.compact) (fun _ _ h => u.compact h) hz.1,?_⟩
  apply AddSubgroup.mem_iInf.mpr
  intro j
  exact u.preserve (P:=(X.full a).tests.sheet (u.link.flag j)) (fun _ _ h => u.selected j h)
    (AddSubgroup.mem_iInf.mp hz.2 _)

theorem along_marked {z : I → Slot.Develop.chains ι}
    (hz : z ∈ (X.observedSlots a).Q.chain n) : u.along z ∈ (Y.signedSlots a).Q.chain (r+n) := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨_,u.simultaneous hx,u.along_evaluation x⟩

theorem along_signed {z : I → Slot.Develop.chains ι}
    (hz : z ∈ (X.signedSlots a).Q.chain n) : u.along z ∈ (Y.signedSlots a).Q.chain (r+n) := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨_,u.simultaneous hx.1,u.along_evaluation x⟩

end HaefligerThurston.Fourier.Vertical.Actor
