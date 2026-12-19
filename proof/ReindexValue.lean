import ReindexFrame

/-! Naturality of the vertical value under all relabelings which
compare the address weights in the forward direction. -/
noncomputable section
namespace HaefligerThurston.Receipt
open Rapid Filter Real Set Metric ThinArray ThinArray.Slit
open scoped Classical ContDiff RealInnerProductSpace
open AffinePlot (Point last)
open Placement.Linear (Relabel)
variable {I J K E F : Type} {a : Weight I} {b : Weight J}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ}

open Smooth Fourier Fourier.Slot Fourier.Vertical
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Z : Stage ι K} {s : I → K} {t : J → K}

namespace Reindex
variable (f : Reindex a b)

open Motion
open Placement.Linear (slots)
variable [FiniteDimensional ℝ F] {e : Space ι ≃L[ℝ] ℝ × F}
    {q : Charts J (Space ι) F} {r : Relabel a b}
    {u : (atIndex Z s).allowed} {p : ℕ}

lemma to_relative (k : f.Matches s t) (u : (atIndex Z s).allowed)
    (x : ((atIndex Z s).directionSlots a u).Q.H n) :
    (relativeMap Z k).map n (((atIndex Z s).directionIncl a u).map n x) =
      ((atIndex Z t).directionIncl b (direction Z k u)).map n ((narrowMap Z k u).map n x) := by
  obtain ⟨z,rfl⟩ := ((atIndex Z s).directionSlots a u).Q.cls_surj n x
  rfl

lemma to_signed (k : f.Matches s t) (x : ((atIndex Z s).signedSlots a).Q.H n) :
    (inclusion (atIndex Z t) b).map n ((signedMap Z k).map n x) =
      (relativeMap Z k).map n ((inclusion (atIndex Z s) a).map n x) := by
  obtain ⟨z,rfl⟩ := ((atIndex Z s).signedSlots a).Q.cls_surj n x
  rfl

variable (P : Prior ι I F (p+1)) (Q : Prior ι J F (p+1)) (e)
include P Q

theorem natural_value (k : (put r).Matches s t)
    (x : ((atIndex Z s).compactSlots a).Q.H (p+1)) :
    value Q (atIndex Z t) b e ((relativeMap Z k).map (p+1) x) =
      (r.projected ℝ F).map (p+1) (value P (atIndex Z s) a e x) := by
  let X := atIndex Z s
  let u := X.chosen
  obtain ⟨y,rfl⟩ := (X.projected_comparison (n:=p) a u
    (Nat.succ_pos p) (P.across X.index) P.euclidean le_rfl).surjective x
  obtain ⟨q,h,l⟩ := frames (direction Z k u).val.axis Z.index e
  have h' : Positive (restrict r q) e := fun i => h (r.slot i)
  rw [to_relative,evaluate Q l h,evaluate P (restricted k l) h']
  exact natural_read k l y

theorem natural_signed (k : (put r).Matches s t)
    (x : ((atIndex Z s).signedSlots a).Q.H (p+1)) :
    signed Q (atIndex Z t) b e ((signedMap Z k).map (p+1) x) =
      (r.projected ℝ F).map (p+1) (signed P (atIndex Z s) a e x) := by
  rw [signed,AddMonoidHom.comp_apply,to_signed,natural_value e P Q k]
  rfl

end Reindex
end HaefligerThurston.Receipt
