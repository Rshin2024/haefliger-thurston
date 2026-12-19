import ReceiptRecover

/-! The chain map on compact representatives in a specified strip. -/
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

open Placement.Linear.Model

def pointwise (q : Charts I (Space ι) F) :
    (I → (FiniteSlot.model (Space ι)).A) →+ (I → (ordinary (ℝ × F)).A) :=
  AddMonoidHom.pi (fun i => ((linearMap (q.frame i)).linear.comp (undo (Space ι))).comp
    (Pi.evalAddMonoidHom _ i))

omit [DecidableEq ι] [Nonempty ι] [FiniteDimensional ℝ F] in
lemma pointwise_val (z : I → (FiniteSlot.model (Space ι)).A) (i : I) :
    pointwise q z i = (linearMap (q.frame i)).linear (undo (Space ι) (z i)) := rfl

lemma read_label (h : Aligned q u.val.axis) (x : X.Entry a n)
    (hx : (X.directionTest a u).active.fits x) :
    pointwise q ((X.full a).evaluate (red (M:=X.modelOf a) x)) ∈ (slots a ℝ F).Q.chain n := by
  choose f g using fun i => FiniteSlot.Interior.lift
    (U:=X.room.total) ⟨x.slot i,((X.direction_iff a u x).mp hx).2 i⟩
  let y : Simplex a ℝ F n := ⟨_,simplex h hx g⟩
  refine ⟨red (M:=family a ℝ F) y,red_mem _,?_⟩
  funext i
  change (Placement.Linear.evaluate a ℝ F i).linear (red _) = _
  rw [Map.linear_red,pointwise_val,recover_slot _ i (f i) (g i),recover,Map.linear_red]
  rfl

lemma grade (h : Aligned q u.val.axis) {z : I → (FiniteSlot.model (Space ι)).A}
    (hz : z ∈ (X.directionSlots a u).Q.chain n) :
    pointwise q z ∈ (slots a ℝ F).Q.chain n := by
  obtain ⟨x,hx,rfl⟩ := hz
  change x ∈ (X.directionTest a u).source.fit n at hx
  rw [FiniteSlot.Test.source_span] at hx
  apply Refinement.map_of_span (f:=(pointwise q).comp (X.full a).evaluate) _ hx
  rintro _ ⟨x,hx,rfl⟩
  exact read_label h x hx

def read (a : Weight I) (h : Aligned q u.val.axis) :
    Assembly.ChainMap (X.directionSlots a u).Q (slots a ℝ F).Q where
  f := pointwise q
  grade _ _ hz := grade h hz
  commute _ z hz := by
    funext i
    change (ordinary (ℝ × F)).d (pointwise q z i) =
      (linearMap (q.frame i)).linear (undo (Space ι) ((FiniteSlot.model (Space ι)).d (z i)))
    obtain ⟨v,hv⟩ := within hz i
    rw [pointwise_val,←hv,Map.commute,Map.commute,recover,recover]

end HaefligerThurston.Receipt
