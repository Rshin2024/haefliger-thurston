import FullSlotStageNormalized
import MotionInvariance
import PlaceInitialLinear
import FourierSlotExistence

/-! Recovering the joint rapid displacement in the original coordinates. -/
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

lemma varying {x : X.Entry a n} {f : I → AffinePlot.Plot (Space ι) n}
    (g : ∀ i, FiniteSlot.ofCompact (f i) = x.slot i) :
    ∃ w : Witness a, Varying w (fun i => (f i).val) := by
  obtain ⟨w,h,y,e⟩ := SmoothFamily.represents (p:=fun t => (x.germ.val t).val) x.germ.good
  obtain ⟨b,hb,hc⟩ := Boxes.unchart (σ:=X.tag) e
  refine ⟨w,b,hb,?_⟩
  have j : Boxes.represent x.germ x.slot := x.rep
  filter_upwards [hc,Represents.uniform y j] with i hi ki
  intro t z
  rw [hi,ki t,←g]
  change (Boxes.frame X.tag).symm
    (Boxes.frame X.tag ((f i).val t |>.val <| (Boxes.frame X.tag).symm (Boxes.frame X.tag z)))-z = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

omit [FiniteDimensional ℝ F] [DecidableEq ι] [Nonempty ι] in
lemma moderate (q : Charts I (Space ι) F) (w : Witness a)
    {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : I → A →L[ℝ] B) (h : ∀ i, ‖L i‖ ≤ q.C) :
    Moderate w.val (fun i => ‖L i‖) :=
  ⟨fun _ => norm_nonneg _,(Assembly.Rates.Cost.constant _ _ q.nn).smaller h⟩

omit [FiniteDimensional ℝ F] in
lemma varied (q : Charts I (Space ι) F) {x : X.Entry a n}
    {f : I → AffinePlot.Plot (Space ι) n} (g : ∀ i, FiniteSlot.ofCompact (f i) = x.slot i) :
    ∃ w : Witness a, Varying w (fun i => (changed (q.frame i) (f i)).val) := by
  obtain ⟨w,h⟩ := varying g
  exact ⟨w,Placement.Linear.Initial.varying_change q.frame h
    (moderate q w _ q.out) (moderate q w _ q.back) (Eventually.of_forall (fun i => le_rfl))⟩

end HaefligerThurston.Receipt
