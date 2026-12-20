import ReceiptTransition
import FullSlotIntersection

/-! The degree-p value on relative homology defined using any
one permissible direction. Only lower homology is assumed. -/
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

structure Prior (ι I F : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (n : ℕ) : Prop where
  euclidean : Basis.AcyclicBelow (ordinary (Space ι)).complex n
  across : ∀ i : ι, Family.Low I (Boxes.Free ({i} : Set ι)) n
  strip : ∀ b : Weight I, Lower b ℝ F n
  thin : Family.Low I F n

def pullback {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (h : Function.Bijective f) (g : A →+ C) : B →+ C :=
  g.comp (AddEquiv.ofBijective f h).symm.toAddMonoidHom

lemma pullback_eq {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (h : Function.Bijective f) (g : A →+ C) (x : A) :
    pullback f h g (f x) = g x := congrArg g ((AddEquiv.ofBijective f h).symm_apply_apply x)

lemma common_class {w : X.allowed} {z : I → (FiniteSlot.model (Space ι)).A}
    (hx : z ∈ (X.directionSlots a u).Q.cycles n) (hy : z ∈ (X.directionSlots a w).Q.cycles n) :
    (X.directionIncl a u).map n ((X.directionSlots a u).Q.cls n ⟨z,hx⟩) =
      (X.directionIncl a w).map n ((X.directionSlots a w).Q.cls n ⟨z,hy⟩) := by
  rw [ChainMap.map_cls,ChainMap.map_cls]
  exact congrArg ((X.compactSlots a).Q.cls n) (Subtype.ext rfl)

variable (P : Prior ι I F (p+1))
include P

def along (a : Weight I) (h : Aligned q u.val.axis) :
    (X.compactSlots a).Q.H (p+1) →+ (slots a ℝ F).Q.H (p+1) :=
  pullback ((X.directionIncl a u).map (p+1)) (X.projected_comparison (n:=p) a u
    (Nat.succ_pos p) (P.across X.index) P.euclidean le_rfl) ((read a h).map (p+1))

lemma along_eval (h : Aligned q u.val.axis) (x : (X.directionSlots a u).Q.H (p+1)) :
    along P a h ((X.directionIncl a u).map (p+1) x) = (read a h).map (p+1) x := by
  unfold along
  rw [pullback_eq]

set_option maxHeartbeats 600000 in
theorem independent (a : Weight I) {w : X.allowed}
    (h : Aligned q u.val.axis) (k : Aligned q' w.val.axis)
    (s : Positive q e) (t : Positive q' e) : along P a h = along P a k := by
  apply AddMonoidHom.ext
  intro z
  obtain ⟨c,rfl⟩ := (X.projected_comparison (n:=p) a u
    (Nat.succ_pos p) (P.across X.index) P.euclidean le_rfl).surjective z
  obtain ⟨x,rfl⟩ := (X.directionSlots a u).Q.cls_surj (p+1) c
  obtain ⟨y,hy,gy,d⟩ := X.common_projected a u w (Nat.succ_pos p)
    (P.across X.index) P.euclidean x.property
  rw [←((X.directionSlots a u).Q.cls_eq (p+1) ⟨y,hy⟩ x).mpr d,along_eval]
  rw [common_class hy gy,along_eval]
  exact (agreement (p:=p) (u:=u) (v:=w) h k s t P.strip P.thin ⟨y,hy⟩ ⟨y,gy⟩ rfl).symm

def value (X : Stage ι I) (a : Weight I) (e : Space ι ≃L[ℝ] ℝ × F) :
    (X.compactSlots a).Q.H (p+1) →+ (slots a ℝ F).Q.H (p+1) :=
  along P a (frames X.chosen.val.axis X.index e).choose_spec.2

theorem evaluate (h : Aligned q u.val.axis) (s : Positive q e)
    (x : (X.directionSlots a u).Q.H (p+1)) :
    value P X a e ((X.directionIncl a u).map (p+1) x) = (read a h).map (p+1) x := by
  obtain ⟨t,k⟩ := (frames X.chosen.val.axis X.index e).choose_spec
  rw [value,independent P a (u:=X.chosen) (w:=u) k h t s,along_eval]

end HaefligerThurston.Receipt
