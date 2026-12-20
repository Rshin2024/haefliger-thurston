import ReceiptValue

/-! Normalized signed chains include in the compact relative model.
Every compact cycle admits the same class after signed projection. -/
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

open HaefligerThurston.Vertical Assembly

def inclusion (X : Stage ι I) (a : Weight I) :
    ChainMap (X.signedSlots a).Q (X.compactSlots a).Q where
  f := AddMonoidHom.id _
  grade := by
    rintro n _ ⟨z,hz,rfl⟩
    exact ⟨z,hz.1.1,rfl⟩
  commute _ _ _ := rfl

lemma fixed {z : I → (FiniteSlot.model (Space ι)).A}
    (h : z ∈ (X.signedSlots a).Q.chain n) (i : I) :
    project (FiniteSlot.model (Space ι)) (z i) = z i := by
  obtain ⟨x,hx,rfl⟩ := h
  have e := (normalized_iff.mp (show x ∈ (normalized (X.full a).tests).fit n from hx)).2
  exact ((FiniteSlot.Splicing.signed_eval (D:=X.full a) x i).symm.trans
    (congrArg (fun z => (X.full a).evaluate z i) e))

def operation (f : (FiniteSlot.model (Space ι)).A →+ (FiniteSlot.model (Space ι)).A) :
    (I → (FiniteSlot.model (Space ι)).A) →+ (I → (FiniteSlot.model (Space ι)).A) :=
  AddMonoidHom.pi (fun i => f.comp (Pi.evalAddMonoidHom _ i))

def sign (X : Stage ι I) [IsEmpty X.selectedAxis] (a : Weight I) :
    ChainMap (X.compactSlots a).Q (X.signedSlots a).Q where
  f := operation (project (FiniteSlot.model (Space ι)))
  grade := by
    rintro n _ ⟨z,hz,rfl⟩
    have e : z ∈ selected (X.full a).tests n :=
      (mem_selected _).mpr ⟨hz,fun j => isEmptyElim j⟩
    exact ⟨_,projected e,funext (FiniteSlot.Splicing.signed_eval (D:=X.full a) z)⟩
  commute _ _ _ := funext (fun _ => commute _ _)

theorem retract [IsEmpty X.selectedAxis] (z : (X.signedSlots a).Q.H n) :
    (sign X a).map n ((inclusion X a).map n z) = z := by
  obtain ⟨x,rfl⟩ := (X.signedSlots a).Q.cls_surj n z
  rw [ChainMap.map_cls,ChainMap.map_cls]
  exact congrArg ((X.signedSlots a).Q.cls n) (Subtype.ext (funext (fixed x.property.1)))

theorem section_eq [IsEmpty X.selectedAxis] (z : (X.compactSlots a).Q.H n) :
    (inclusion X a).map n ((sign X a).map n z) = z := by
  obtain ⟨x,rfl⟩ := (X.compactSlots a).Q.cls_surj n z
  obtain ⟨v,hv,r⟩ := (X.compactSlots a).lift_cycle n x.property
  rw [ChainMap.map_cls,ChainMap.map_cls]
  symm
  apply ((X.compactSlots a).Q.cls_eq n _ _).mpr
  let c := cylinder (X.modelOf a) v
  have k : c ∈ (X.compact a).fit (n+1) := hom.kernel _ hv.1
  have t := (X.compactSlots a).diff (n+1) c k
  refine ⟨_,⟨c,k,rfl⟩,?_⟩
  refine t.trans ?_
  change (X.full a).evaluate ((X.modelOf a).d (cylinder (X.modelOf a) v)) =
    x.val - operation (project _) x.val
  rw [hom_eq _ v hv.2,map_sub,←r]
  exact congrArg ((X.full a).evaluate v - ·)
    (funext (FiniteSlot.Splicing.signed_eval (D:=X.full a) v))

end HaefligerThurston.Receipt
