import FiniteDirect.Order
import FiniteDirect.GermFiber

/-!
# Finite data for a map to the framed Cʳ germ space

A finite cover carries local transverse coordinates, local frames and
transition arrows. All functions are total, with conditions imposed only
on the indicated sets. Each weight has support inside its own open set.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval
open Hur

structure FramedCover (n m : ℕ) (X : Type) [TopologicalSpace X] where
  U : IX m → Set X
  isOpen : ∀ i, IsOpen (U i)
  v : IX m → X → Model n
  a : IX m → IX m → X → Arrow (Model n)
  M : IX m → X → FiniteGerms.GL (Model n)
  cv : ∀ i, ContinuousOn (v i) (U i)
  ca : ∀ i j, ContinuousOn (a i j) (U i ∩ U j)
  cM : ∀ i, ContinuousOn (M i) (U i)
  source : ∀ i j x, x ∈ U i → x ∈ U j → src (a i j x) = v i x
  target : ∀ i j x, x ∈ U i → x ∈ U j → tgt (a i j x) = v j x
  identity : ∀ i x, x ∈ U i → a i i x = unit (v i x)
  product : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
    RepresentsProduct (a i j x) (a j k x) (a i k x)
  frame : ∀ i j x, x ∈ U i → x ∈ U j → derivative (a i j x) * M i x = M j x
  w : C(X,S m)
  support : ∀ i, closure {x | (w x).val i ≠ 0} ⊆ U i

variable {n m : ℕ} {X : Type} [TopologicalSpace X]

structure FramedString (n m : ℕ) where
  str : Strings (Model n) m
  M : IX m → FiniteGerms.GL (Model n)
  frame : ∀ i j, derivative (str.val.2 i j) * M i = M j

def FramedCover.Matches (d : FramedCover n m X) (x : X) (s : FramedString n m) : Prop :=
  (∀ i, (d.w x).val i ≠ 0 → s.str.val.1 i = d.v i x ∧ s.M i = d.M i x) ∧
  (∀ i j, (d.w x).val i ≠ 0 → (d.w x).val j ≠ 0 → s.str.val.2 i j = d.a i j x)

end FiniteOrderTools.FiniteGerms
