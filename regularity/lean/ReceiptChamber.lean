import ReceiptTranslate

/-! The chamber comparison on actual chain representatives. -/
noncomputable section
namespace HaefligerThurston.Receipt
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped Classical ContDiff RealInnerProductSpace
open Smooth Fourier Fourier.Slot Fourier.Vertical Motion
open Placement.Linear (ordinary linearMap changed slots family readSlots)
variable {ι I F : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X Y : Stage ι I} {q q' : Charts I (Space ι) F}
  {a : Weight I} {n p r : ℕ} {u : X.allowed}

open AffinePlot (corner Point last)
open Placement.Linear.Model
namespace Edge
variable (g : Actor a X Y 0) 

lemma on_label (c : Boxes.Key X.tag) (x : X.Entry a n) (i : I)
    (k : FiniteSlot.Inner (X.room.cell c) (x.slot i)) :
    undo (Space ι) (((Y.full a).atSlot i).linear ((main g).linear (red (M:=X.modelOf a) x))) =
      (spatial g c i).ordinaryMap.linear
        (undo (Space ι) (((X.full a).atSlot i).linear (red (M:=X.modelOf a) x))) := by
  obtain ⟨v,hv⟩ := FiniteSlot.Interior.lift (U:=X.room.cell c) ⟨x.slot i,k⟩
  rw [Map.linear_red]
  change undo _ ((Y.full a).evaluate (red (M:=Y.modelOf a) (applyTo g x)) i) =
    (spatial g c i).ordinaryMap.linear
      (undo _ ((X.full a).evaluate (red (M:=X.modelOf a) x) i))
  rw [recover_slot _ _ _ (on_plot g c x i k v hv),recover_slot _ _ v hv,recover,recover,
    Map.linear_red]
  rfl

lemma on_room (c : Boxes.Key X.tag) {z : X.chains a} (h : z ∈ X.roomSpan a u c n) (i : I) :
    undo (Space ι) ((Y.full a).evaluate ((main g).linear z) i) =
      (spatial g c i).ordinaryMap.linear (undo (Space ι) ((X.full a).evaluate z i)) := by
  apply Refinement.eq_of_span (f:=(undo (Space ι)).comp
      (((Y.full a).atSlot i).linear.comp (main g).linear))
    (g:=(spatial g c i).ordinaryMap.linear.comp
      ((undo (Space ι)).comp ((X.full a).atSlot i).linear)) _ h
  rintro _ ⟨x,_,hx,rfl⟩
  exact on_label g c x i (hx i)

end Edge
end HaefligerThurston.Receipt
