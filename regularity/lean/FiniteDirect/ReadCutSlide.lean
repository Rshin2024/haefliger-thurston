import FiniteDirect.Order
import FiniteDirect.FrameRealize

/-!
# Restrict a finite framed cover along a parameter map

In particular a cover on a cylinder gives a homotopy. At its initial
end only the entries of nonzero weight have to agree with the input.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.FramedCover
open scoped Topology unitInterval
variable {n m : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def pull (d : FramedCover n m X) (f : C(Y,X)) : FramedCover n m Y where
  U i := {y | f y ∈ d.U i}
  isOpen i := (d.isOpen i).preimage f.continuous
  v i y := d.v i (f y)
  a i j y := d.a i j (f y)
  M i y := d.M i (f y)
  cv i := (d.cv i).comp f.continuous.continuousOn (fun _ h => h)
  ca i j := (d.ca i j).comp f.continuous.continuousOn (fun _ h => h)
  cM i := (d.cM i).comp f.continuous.continuousOn (fun _ h => h)
  source i j y := d.source i j (f y)
  target i j y := d.target i j (f y)
  identity i y := d.identity i (f y)
  product i j k y := d.product i j k (f y)
  frame i j y := d.frame i j (f y)
  w := d.w.comp f
  support i _ h := d.support i (f.continuous.closure_preimage_subset
    {x | (d.w x).val i ≠ 0} h)

lemma realize_pull (d : FramedCover n m X) (f : C(Y,X)) (y : Y) :
    (d.pull f).realize y = d.realize (f y) := by
  obtain ⟨s,hs⟩ := d.matched (f y)
  exact ((d.pull f).realize_eq y s hs).trans (d.realize_eq (f y) s hs).symm

def pullAt (H : FramedCover n m (I × X)) (t : I) : FramedCover n m X :=
  H.pull ⟨fun x => (t,x),continuous_const.prodMk continuous_id⟩

def pullEnd (H : FramedCover n m (I × X)) : FramedCover n m X := H.pullAt 1

lemma realize_pullAt (H : FramedCover n m (I × X)) (t : I) (x : X) :
    (H.pullAt t).realize x = H.realize (t,x) := H.realize_pull _ x

lemma realize_pullEnd (H : FramedCover n m (I × X)) (x : X) :
    H.pullEnd.realize x = H.realize (1,x) := H.realize_pullAt 1 x

lemma slide (d : FramedCover n m X) (H : FramedCover n m (I × X))
    (w : ∀ t x, H.w (t,x) = d.w x)
    (v : ∀ i x, (d.w x).val i ≠ 0 → H.v i (0,x) = d.v i x)
    (a : ∀ i j x, (d.w x).val i ≠ 0 → (d.w x).val j ≠ 0 → H.a i j (0,x) = d.a i j x)
    (M : ∀ i x, (d.w x).val i ≠ 0 → H.M i (0,x) = d.M i x) :
    d.realize.Homotopic H.pullEnd.realize := by
  have e : d.realize = (H.pullAt 0).realize :=
    d.realize_congr _ (ContinuousMap.ext fun x => (w 0 x).symm)
      (fun i x h => (v i x h).symm)
      (fun i j x hi hj => (a i j x hi hj).symm)
      (fun i x h => (M i x h).symm)
  rw [e]
  exact ⟨⟨H.realize,fun x => (H.realize_pullAt 0 x).symm,fun x => (H.realize_pullEnd x).symm⟩⟩

end FiniteOrderTools.FiniteGerms.FramedCover
