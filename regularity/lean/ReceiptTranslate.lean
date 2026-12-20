import ReceiptAction

/-! The induced action on lists and its geometric form for a
compact representative supported in just one source chamber. -/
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

def localMap (i : I) :
    (FiniteSlot.model (Space ι)).A →+ (FiniteSlot.model (Space ι)).A :=
  extend (fun _ x => gen (M:=FiniteSlot.model (Space ι)) (atPlace g i x))

def applyAll : (I → (FiniteSlot.model (Space ι)).A) →+ (I → (FiniteSlot.model (Space ι)).A) :=
  AddMonoidHom.pi (fun i => (localMap g i).comp (Pi.evalAddMonoidHom _ i))

lemma execute_eval (z : X.chains a) :
    applyAll g ((X.full a).evaluate z) = (Y.full a).evaluate ((main g).linear z) := by
  apply on_gen (f:=(applyAll g).comp (X.full a).evaluate)
    (g:=(Y.full a).evaluate.comp (main g).linear)
  intro k x
  funext i
  change localMap g i (((X.full a).atSlot i).linear (gen x)) =
    ((Y.full a).atSlot i).linear ((main g).linear (gen x))
  rw [Map.linear_gen,Map.linear_gen,Map.linear_gen,localMap,extend_gen]
  exact congrArg (gen (M:=FiniteSlot.model (Space ι))) (at_slot g x i)

def translation (c : Boxes.Key X.tag) (_i : I) := g.link.translation c

def spatial (c : Boxes.Key X.tag) (i : I) := Arrow.position g (translation g c) i

lemma on_plot (c : Boxes.Key X.tag) (x : X.Entry a n) (i : I)
    (k : FiniteSlot.Inner (X.room.cell c) (x.slot i)) (v : AffinePlot.Plot (Space ι) n)
    (h : FiniteSlot.ofCompact v = x.slot i) :
    FiniteSlot.ofCompact ((spatial g c i).plot v) = (applyTo g x).slot i := by
  apply FiniteSlot.Plot.ext
  intro t
  apply Equiv.ext
  intro p
  obtain ⟨z,rfl⟩ := (spatial g c i).perm.surjective p
  change (spatial g c i).perm ((FiniteSlot.ofCompact v).val t
    ((spatial g c i).perm.symm ((spatial g c i).perm z))) = _
  rw [Equiv.symm_apply_apply,h]
  exact (g.execute_cell i (x.allowed i) k t z).symm

end Edge
end HaefligerThurston.Receipt
