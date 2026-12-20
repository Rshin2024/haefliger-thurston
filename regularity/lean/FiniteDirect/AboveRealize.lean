import FiniteDirect.Order
import FiniteDirect.AboveCompatible
import FiniteDirect.ReadCutOrder

/-!
# Realization of a family of compatible coordinates

Each based coordinate provides a formal arrow with source zero.
Only its endpoint, derivative and pairwise ratios enter the realization.
Inactive coordinates can be arbitrary.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Above
open Nerve Filter Hur
open scoped Topology unitInterval

variable {n k m : ℕ} {X : Type} [TopologicalSpace X]

def rooted (B : FrameGroup n) (f : IX k → Coord n) : FramedString n k where
  str := ⟨(fun i => tip (f i),fun i j => ratio (f i) (f j)),
    fun i j => ratio_start _ _,
    fun i j => ((leg (f i)).ratio (leg (f j))).finish,
    fun i => congrArg Link.val (Link.ratio_self (leg (f i))),
    fun i j l => Link.ratio_witness (leg (f i)) (leg (f j)) (leg (f l))⟩
  M i := derivative (pin (f i)) * B
  frame i j := by
    change derivative (ratio (f i) (f j)) * (derivative (pin (f i)) * B) =
      derivative (pin (f j)) * B
    rw [← mul_assoc,ratio_derivative]

lemma rooted_restrict (B : FrameGroup n) (f : IX k → Coord n) (v : IX m → IX k) :
    ReadCut.restrict v (rooted B f) = rooted B (f ∘ v) := rfl

lemma rooted_congr (B : FrameGroup n) {f g : IX k → Coord n}
    (h : ∀ i, f i =ᶠ[𝓝 0] g i) (u : S k) :
    (rooted B f).point u = (rooted B g).point u := by
  apply FramedString.point_congr
  · exact fun i _ => congrArg tgt (pin_congr (h i))
  · intro i j _ _
    have e := pin_product (f i) (f j)
    rw [pin_congr (h i),pin_congr (h j)] at e
    exact (ratio_unique e).symm
  · exact fun i _ => congrArg (fun p => derivative p * B) (pin_congr (h i))

lemma continuous_rooted (B : FrameGroup n) (f : IX k → X → Coord n) (w : C(X,S k))
    (U : IX k → Set X) (ho : ∀ i, IsOpen (U i)) (T : Tube n X)
    (hd : Diagonal T) (h : ∀ i, Compatible T (U i) (f i))
    (hs : ∀ i, closure {x | (w x).val i ≠ 0} ⊆ U i) :
    Continuous (fun x => (rooted B (fun i => f i x)).point (w x)) := by
  let d : FramedCover n k X :=
    { U := U
      isOpen := ho
      v := fun i x => tip (f i x)
      a := fun i j x => ratio (f i x) (f j x)
      M := fun i x => derivative (pin (f i x)) * B
      cv := fun i _ hx => ((h i).tip_cont (ho i) hx).continuousWithinAt
      ca := fun i j _ hx =>
        ((h i).ratio_cont (h j) hd (ho i) (ho j) hx.1 hx.2).continuousWithinAt
      cM := fun i _ hx => (((h i).der_cont (ho i) hx).mul continuousAt_const).continuousWithinAt
      source := fun i j _ _ _ => ratio_start _ _
      target := fun i j x _ _ => ((leg (f i x)).ratio (leg (f j x))).finish
      identity := fun i x _ => (rooted B (fun i => f i x)).str.property.identity i
      product := fun i j l x _ _ _ => (rooted B (fun i => f i x)).str.property.product i j l
      frame := fun i j x _ _ => (rooted B (fun i => f i x)).frame i j
      w := w
      support := hs }
  exact d.realize.continuous.congr fun x =>
    d.realize_eq x _ ⟨fun _ _ => ⟨rfl,rfl⟩,fun _ _ _ _ => rfl⟩

end FiniteOrderTools.FiniteGerms.Above
