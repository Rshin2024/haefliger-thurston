import ReceiptChamber

/-! Internal comparison applied to one actual chamber term. -/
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

variable (P : Prior ι I F (p+1)) (e : Space ι ≃L[ℝ] ℝ × F)
include P e

theorem chamber (v : Y.allowed) (h : g.Placement) (c : Boxes.Key X.tag)
    (z : (X.directionSource a u).C.cycles (p+1)) (d : z.val ∈ X.roomSpan a u c (p+1))
    (y : (Y.directionSlots a v).Q.cycles (p+1))
    (hy : y.val = applyAll g ((X.full a).evaluate z.val)) :
    value P Y a e ((Y.directionIncl a v).map (p+1) ((Y.directionSlots a v).Q.cls (p+1) y)) =
      value P X a e ((X.directionIncl a u).map (p+1)
        ((X.directionSlots a u).project.map (p+1) ((X.directionSource a u).C.cls (p+1) z))) := by
  obtain ⟨q,s,k⟩ := frames u.val.axis X.index e
  obtain ⟨q',t,l⟩ := frames v.val.axis Y.index e
  have b : Arrow.Along q X := Arrow.along_axis q k u.property
  rw [evaluate P l t,evaluate P k s]
  simp only [Assembly.ChainMap.map_cls]
  apply Arrow.invariance (u:=g) (v:=translation g c) h b s t
    (fun i => (b.read i _).trans (g.link.translation_perp c (b.used i)))
    (Nat.cast_nonneg (Fintype.card ι)) (fun _ => g.link.translation_size c) P.strip P.thin
    (z:=fun i => undo _ ((X.full a).evaluate z.val i))
  · exact fun _ => rfl
  intro i
  change pointwise q' y.val i = _
  rw [pointwise_val,hy,execute_eval,on_room g c d i]
  rfl

end Edge
end HaefligerThurston.Receipt
