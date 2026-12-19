import FourierRootSection
/-!
# A canonical preimage of every initial strip cycle under the signed degree-p evaluation
-/
noncomputable section
namespace HaefligerThurston.Fourier.Root
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open AffinePlot.Stairs
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tower.Light (inclusion)
variable {ι I J : Type} [Fintype ι] {n r m k b p : ℕ}
    {A W T δ : ℝ}

open ThinArray
open Motion
open Placement.Linear (ordinary linearMap slots family changed readSlots)
open Placement.Linear.Model
open Fourier.Vertical
variable [DecidableEq ι] [Nonempty ι] {X : Stage ι I}
    {a : Weight I} {w : Witness a} {d : X.allowed} {f : I→Plot (Space ι) n}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {q : Charts I (Space ι) F}

open Assembly

def enter (a : Weight I) (e : X.reserved=∅) (h : Aligned q d.val.axis) :
    ChainMap (slots a ℝ F).Q (X.directionSlots a d).Q where
  f := write q
  grade _ _ k := in_grade e h k
  commute _ z _ := by
    funext i
    change (FiniteSlot.model (Space ι)).d (write q z i) =
      (Receipt.embed _).linear ((linearMap (q.frame i).symm).linear ((ordinary (ℝ × F)).d (z i)))
    rw [write_val,Map.commute,Map.commute]

omit [DecidableEq ι] [Nonempty ι] [FiniteDimensional ℝ F] in
lemma read_write (z : I→(ordinary (ℝ × F)).A) :
    Receipt.pointwise q (write q z)=z := by
  funext i
  rw [Receipt.pointwise_val,write_val,Receipt.recover]
  exact Placement.Linear.linear_restore (q.frame i).symm (z i)

lemma restore (e : X.reserved=∅) (h : Aligned q d.val.axis)
    (z : (slots a ℝ F).Q.H n) :
    (Receipt.read a h).map n ((enter a e h).map n z)=z := by
  obtain ⟨v,rfl⟩ := (slots a ℝ F).Q.cls_surj _ z
  rw [ChainMap.map_cls,ChainMap.map_cls]
  exact congrArg ((slots a ℝ F).Q.cls n) (Subtype.ext (read_write (q:=q) v.val))

omit [DecidableEq ι] [Nonempty ι] in
lemma empty (e : X.reserved=∅) : IsEmpty X.selectedAxis := by
  refine ⟨fun j => ?_⟩
  have a : j.val∈X.reserved := X.selected j.property
  exact Set.notMem_empty _ (e ▸ a)

def initial (e : X.reserved=∅) (h : Aligned q d.val.axis) (z : (slots a ℝ F).Q.cycles n) :
    (X.signedSlots a).Q.cycles n :=
  letI := empty e
  (Receipt.sign X a).cyc n ((X.directionIncl a d).cyc n ((enter a e h).cyc n z))

lemma initial_val (e : X.reserved=∅) (h : Aligned q d.val.axis)
    (z : (slots a ℝ F).Q.cycles n) (i : I) :
    (initial e h z).val i =
      _root_.HaefligerThurston.Vertical.project (FiniteSlot.model (Space ι))
        ((Receipt.embed (Space ι)).linear ((linearMap (q.frame i).symm).linear (z.val i))) := rfl

theorem signed_value (P : Receipt.Prior ι I F (p+1)) (e : X.reserved=∅)
    (h : Aligned q d.val.axis) {L : Space ι≃L[ℝ]ℝ×F} (b : Motion.Positive q L)
    (z : (slots a ℝ F).Q.cycles (p+1)) :
    Receipt.signed P X a L ((X.signedSlots a).Q.cls (p+1) (initial e h z)) =
      (slots a ℝ F).Q.cls (p+1) z := by
  have : IsEmpty X.selectedAxis := empty e
  have k := Receipt.signed_eval P h b
    ((enter a e h).map (p+1) ((slots a ℝ F).Q.cls (p+1) z))
  exact k.trans (restore e h _)


end HaefligerThurston.Fourier.Root
