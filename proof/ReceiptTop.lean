import ReceiptSigned

/-! The top-degree map on normalized vertical classes and the
lower-degree vanishing needed to remove higher faces. -/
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
open ThinArray.Slit
variable {e : Space ι ≃L[ℝ] ℝ × F} {v : Y.allowed}

open Assembly
variable (P : Prior ι I F (p+1))
include P

def signed (X : Stage ι I) (a : Weight I) (e : Space ι ≃L[ℝ] ℝ × F) :
    (X.signedSlots a).Q.H (p+1) →+ (slots a ℝ F).Q.H (p+1) :=
  (value P X a e).comp ((inclusion X a).map (p+1))

theorem signed_eval [IsEmpty X.selectedAxis] (h : Aligned q u.val.axis) (s : Positive q e)
    (x : (X.directionSlots a u).Q.H (p+1)) :
    signed P X a e ((sign X a).map (p+1) ((X.directionIncl a u).map (p+1) x)) =
      (read a h).map (p+1) x := by
  rw [signed,AddMonoidHom.comp_apply,section_eq,evaluate P h s]

theorem selected (X : Stage ι I) (a : Weight I) (j : X.selectedAxis) (hn : n ≤ p+1) :
    Subsingleton ((X.signedSlots a).Q.H n) :=
  X.signed_vanish a (Nat.succ_pos p) (P.across _) P.euclidean j hn

theorem lower (X : Stage ι I) (a : Weight I) (hn : n < p+1) :
    Subsingleton ((X.signedSlots a).Q.H n) := by
  cases isEmpty_or_nonempty X.selectedAxis with
  | inl h =>
    have c := X.projected_lower a (Nat.succ_pos p) (P.across _) P.euclidean hn
    have j : Function.Injective ((inclusion X a).map n) :=
      Function.LeftInverse.injective (g:=(sign X a).map n) (fun _ => retract _)
    exact j.subsingleton
  | inr h => exact selected P X a h.some hn.le

theorem onto [IsEmpty X.selectedAxis] (a : Weight I) (u : X.allowed)
    (z : (X.signedSlots a).Q.H (p+1)) :
    ∃ x : (X.directionSlots a u).Q.cycles (p+1), (sign X a).map (p+1)
      ((X.directionIncl a u).map (p+1) ((X.directionSlots a u).Q.cls (p+1) x)) = z := by
  obtain ⟨c,hc⟩ := (X.projected_comparison (n:=p) a u
    (Nat.succ_pos p) (P.across X.index) P.euclidean le_rfl).surjective ((inclusion X a).map _ z)
  obtain ⟨x,rfl⟩ := (X.directionSlots a u).Q.cls_surj (p+1) c
  exact ⟨x,(congrArg ((sign X a).map (p+1)) hc).trans (retract z)⟩

end HaefligerThurston.Receipt
