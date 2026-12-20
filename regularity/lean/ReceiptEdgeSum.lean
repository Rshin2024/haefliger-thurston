import ReceiptEdge
import FourierVerticalPreserve

/-! Reassemble a finite sum over the connected chambers. -/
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

open Assembly
variable (P : Prior ι I F (p+1)) (e : Space ι ≃L[ℝ] ℝ × F)
  {v : Y.allowed} (h : g.Placement) (j : Relative g) (k : Active g u v)

lemma compare (x : (X.directionSlots a u).Q.H n) :
    (compact g j).map n ((X.directionIncl a u).map n x) =
      (Y.directionIncl a v).map n ((narrow g k).map n x) := by
  obtain ⟨z,rfl⟩ := (X.directionSlots a u).Q.cls_surj _ x
  rfl

include h k
theorem invariance (x : (X.compactSlots a).Q.H (p+1)) :
    value P Y a e ((compact g j).map (p+1) x) = value P X a e x := by
  obtain ⟨w,rfl⟩ := (X.projected_comparison (n:=p) a u (Nat.succ_pos p)
    (P.across X.index) P.euclidean le_rfl).surjective x
  obtain ⟨z,hz,rfl⟩ := X.room_classes a u (Nat.succ_pos p) (P.across X.index) P.euclidean w
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [compare g j k]
  exact chamber g P e v h c (z c) (hz c)
    ((narrow g k).cyc (p+1) ((X.directionSlots a u).project.cyc (p+1) (z c))) rfl

omit k in
theorem signed_invariance (x : (X.signedSlots a).Q.cycles (p+1))
    (y : (Y.signedSlots a).Q.cycles (p+1)) (hy : y.val = applyAll g x.val) :
    signed P Y a e ((Y.signedSlots a).Q.cls (p+1) y) =
      signed P X a e ((X.signedSlots a).Q.cls (p+1) x) := by
  have r : Relative g := fun _ _ u => g.compact u _ _
  have s : Active g X.chosen (g.link.extend X.chosen) := fun _ u => g.direction u _ _
  have q := invariance g P e h r s ((inclusion X a).map (p+1) ((X.signedSlots a).Q.cls (p+1) x))
  refine Eq.trans ?_ q
  apply congrArg (value P Y a e)
  exact congrArg ((Y.compactSlots a).Q.cls (p+1)) (Subtype.ext hy)

end Edge
end HaefligerThurston.Receipt
