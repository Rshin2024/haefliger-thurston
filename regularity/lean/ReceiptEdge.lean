import ReceiptComparison

/-! The value on top homology is unchanged by a degree-zero actor.
Only its support and exterior tests enter this algebraic step. -/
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

def Active (u : X.allowed) (v : Y.allowed) :=
  ∀ {n : ℕ} (x : X.Entry a n), (X.directionTest a u).active.fits x →
    (Y.directionTest a v).active.fits (applyTo g x)

def Relative :=
  ∀ {n : ℕ} (x y : X.Entry a n), (X.full a).tests.compact.same x y →
    (Y.full a).tests.compact.same (applyTo g x) (applyTo g y)

lemma diff {z : X.chains a} :
    (Y.full a).evaluate ((main g).linear ((X.modelOf a).d z)) =
      (fun i => (FiniteSlot.model (Space ι)).d (applyAll g ((X.full a).evaluate z) i)) := by
  rw [execute_eval,←Map.commute]
  exact funext fun i => (((Y.full a).atSlot i).commute _).symm

def compact (h : Relative g) : ChainMap (X.compactSlots a).Q (Y.compactSlots a).Q where
  f := applyAll g
  grade := by
    rintro n _ ⟨z,hz,rfl⟩
    refine ⟨_,FiniteSlot.Test.maps (F:=main g) (fun x y => h x y) hz,?_⟩
    exact (execute_eval _ _).symm
  commute := by
    rintro n _ ⟨z,hz,rfl⟩
    change (fun i => (FiniteSlot.model (Space ι)).d (applyAll g ((X.full a).evaluate z) i)) =
      applyAll g ((X.compactSlots a).Q.d _)
    rw [←diff,←execute_eval]
    exact congrArg (applyAll g) ((X.compactSlots a).diff _ _ hz).symm

def narrow {v : Y.allowed} (h : Active g u v) :
    ChainMap (X.directionSlots a u).Q (Y.directionSlots a v).Q where
  f := applyAll g
  grade := by
    rintro n _ ⟨z,hz,rfl⟩
    exact ⟨_,(X.directionTest a u).map_source (Y.directionTest a v) (main g)
      (fun x => h x) hz,(execute_eval _ _).symm⟩
  commute := by
    rintro n _ ⟨z,hz,rfl⟩
    change (fun i => (FiniteSlot.model (Space ι)).d (applyAll g ((X.full a).evaluate z) i)) =
      applyAll g ((X.directionSlots a u).Q.d _)
    rw [←diff,←execute_eval]
    exact congrArg (applyAll g) ((X.directionSlots a u).diff _ _ hz).symm

end Edge
end HaefligerThurston.Receipt
