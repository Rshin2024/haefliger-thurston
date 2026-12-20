import ReceiptTop
import FourierVerticalAction
import FourierVerticalCell
import FullSlotRooms

/-! Degree-zero actions on actual enlarged entries are maps
of the based vertical simplicial models. -/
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

def applyTo (x : X.Entry a n) : Y.Entry a n :=
  g.act x (fun _ => last 0) corner

lemma natural (x : X.Entry a n) {m : ℕ} (v : Fin (m+1) → Fin (n+1)) :
    applyTo g (x.pull (corner ∘ v)) = (applyTo g x).pull (corner ∘ v) := by
  rw [applyTo,applyTo,g.act_pull_left,g.act_pull]
  simp only [AffinePlot.bary_corner,Function.comp_apply]

lemma based (n : ℕ) :
    applyTo g ((X.modelOf a).base n) = (Y.modelOf a).base n := by
  let v := fun _ : Fin (n+1) => (0:Fin 1)
  have e : applyTo g ((X.modelOf a).base 0) = (Y.modelOf a).base 0 :=
    (Y.modelOf a).vertex _
  have h := natural g ((X.modelOf a).base 0) v
  change applyTo g ((X.modelOf a).pull ((X.modelOf a).base 0) v) =
    (Y.modelOf a).pull (applyTo g ((X.modelOf a).base 0)) v at h
  rwa [e,Placement.Linear.Model.base_pull,Placement.Linear.Model.base_pull] at h

def main : Placement.Linear.Model.Map (X.modelOf a) (Y.modelOf a) where
  f := applyTo g
  based := based g
  pull x v := natural g x v

def atPlace (i : I) (x : FiniteSlot.Plot (Space ι) n) : FiniteSlot.Plot (Space ι) n :=
  if h : Fourier.Vertical.Fits X x then
    g.execute i h (fun _ => last 0) corner else FiniteSlot.Plot.base

lemma at_slot (x : X.Entry a n) (i : I) :
    atPlace g i (x.slot i) = (applyTo g x).slot i := by
  rw [atPlace,dite_eq_left (show Fourier.Vertical.Fits X (x.slot i) from x.allowed i)]
  rfl

end Edge
end HaefligerThurston.Receipt
