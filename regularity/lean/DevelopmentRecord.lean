import DevelopmentFire
import FourierVerticalWindow

/-! Changing the observation sheet and undoing the linear compression. -/
noncomputable section
namespace HaefligerThurston.Development.Finite
open Smooth Fourier Fourier.Vertical AffinePlot
open Refinement Refinement.Tuples
open scoped Classical Diagram
open Placement.Linear.Model
variable {ι I J : Type} [Fintype ι] {n m r : ℕ}
    {X Y : Stage ι I} {Z : Stage ι J}
    {a : ThinArray.Weight I} {x : FinPlot ι n}
    {α β : ι → ℝ} (L : Space ι ≃L[ℝ] Space ι)

def linear (x : FinPlot ι n) : FinPlot ι n where
  val := Slot.push L ∘ x.val
  based := by rw [Function.comp_apply,x.based,Slot.push_one]
  valid := Slot.push_valid x.valid _

lemma linear_pull (x : FinPlot ι n) (v : Fin (m+1) → Point n) :
    linear L (x.pull v) = (linear L x).pull v := by
  apply FiniteSlot.Plot.ext
  intro t
  rw [FiniteSlot.Plot.pull_apply]
  change Slot.push L ((x.pull v).val t) = _
  rw [FiniteSlot.Plot.pull_apply,Slot.push_mul,Slot.push_inv]
  rfl

def rotation : Placement.Linear.Model.Map (space ι) (space ι) where
  f := linear L
  based _ := FiniteSlot.Plot.ext (fun _ => Slot.push_one _)
  pull _ _ := linear_pull _ _ _

lemma linear_back (x : FinPlot ι n) : linear L (linear L.symm x) = x := by
  apply FiniteSlot.Plot.ext
  intro t
  apply Equiv.ext
  intro z
  change L (L.symm (x.val t (L (L.symm z)))) = _
  rw [L.apply_symm_apply,L.apply_symm_apply]

lemma rotate_back (z : (space ι).A) : (rotation L).linear ((rotation L.symm).linear z) = z := by
  apply on_gen (f:=(rotation L).linear.comp (rotation L.symm).linear) (g:=AddMonoidHom.id _)
  intro n x
  rw [AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen]
  exact congrArg (gen (M:=space ι)) (linear_back _ _)

def label (α β : ι → ℝ) (x : FinPlot ι n) := linear L.symm (changePlotAt α β x)

def record (α β : ι → ℝ) : (space ι).A →+ Observation ι :=
  extend (fun _ x => encode (gen (M:=space ι) (label L α β x)))

lemma record_gen (α β : ι → ℝ) (x : FinPlot ι n) :
    record L α β (gen (M:=space ι) x) =
      encode (gen (M:=space ι) (label L α β x)) := extend_gen _ _

lemma record_self (α : ι → ℝ) (z : (space ι).A) :
    record L α α z = encode ((rotation L.symm).linear z) := by
  apply on_gen (g:=encode.comp (rotation L.symm).linear)
  intro n x
  rw [record_gen,AddMonoidHom.comp_apply,Map.linear_gen,label,changePlotAt_self]
  rfl

theorem faithful {z : (space ι).A}
    (h : _root_.HaefligerThurston.Vertical.project (space ι) z = z)
    (e : record L α α z = 0) : z=0 := by
  rw [record_self] at e
  have h' := (_root_.HaefligerThurston.Vertical.norm.natural_map (rotation L.symm) z).symm.trans
    (congrArg (rotation L.symm).linear h)
  rw [←rotate_back L z,detects h' e,map_zero]

end HaefligerThurston.Development.Finite
