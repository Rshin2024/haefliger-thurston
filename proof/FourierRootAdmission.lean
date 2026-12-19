import FourierRootStation
import FourierVerticalPreserve
/-!
# Compact arrays in an unrestricted initial stage give actual direction labels
-/
noncomputable section
namespace HaefligerThurston.Fourier.Root
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open AffinePlot.Stairs
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tower.Light (inclusion)
variable {ι I J : Type} [Fintype ι] {n r m k b p : ℕ}
    {A W T δ : ℝ}

open ThinArray
open Motion
open Placement.Linear (ordinary linearMap slots family changed readSlots)
open Placement.Linear.Model
open Fourier.Vertical
variable [DecidableEq ι] [Nonempty ι] {X : Stage ι I}
    {a : Weight I} {w : Witness a} {d : X.allowed} {f : I→Plot (Space ι) n}

omit [DecidableEq ι] [Nonempty ι] in
lemma deep (e : X.reserved=∅) (x : Space ι) (δ : ℝ) : Deep X δ x :=
  ⟨fun _ h => (Set.notMem_empty _ (e ▸ h)).elim,fun _ h => (Set.notMem_empty _ (e ▸ h)).elim⟩

omit [DecidableEq ι] [Nonempty ι] in
lemma whole (e : X.reserved=∅) : X.room.total=Set.univ :=
  Set.eq_univ_of_forall fun z => Deep.room_iff.mpr (deep e z 0)

omit [DecidableEq ι] [Nonempty ι] in
lemma finite (e : X.reserved=∅) (x : Plot (Space ι) n) :
    FiniteSlot.Inner X.room.total (FiniteSlot.ofCompact x) := by
  obtain ⟨b,hb⟩ := x.support
  rw [whole e]
  exact ⟨_,isCompact_closedBall (0:Space ι) b,Set.subset_univ _,fun t => Rapid.Inside.fixes (hb t)⟩

omit [DecidableEq ι] [Nonempty ι] in
lemma unchanged (e : X.reserved=∅) (x : FinPlot ι n) : Fits X x := by
  rintro _ _ ⟨j,_⟩
  exact (Set.notMem_empty _ (e ▸ (show j.val∈X.reserved from j.property))).elim

lemma entry (e : X.reserved=∅) (h : Varying w (fun i => (f i).val)) :
    ∃ x : X.Entry a n, ∀ i, FiniteSlot.ofCompact (f i)=x.slot i := by
  let D := fun i => FiniteSlot.ofCompact (f i)
  have b : Guard X (fun i => (D i).val) :=
    ⟨1,zero_lt_one,Eventually.of_forall (fun _ _ _ t => (Set.notMem_empty _ (e ▸ t)).elim)⟩
  have t : Vanishes a (fun i => (D i).val) := ⟨w,h⟩
  obtain ⟨v,p⟩ := b.germ t (fun i => (D i).valid)
  have u : Slot.Boxes.represent v D := by
    apply Slot.Boxes.eventual p
    exact Eventually.of_forall (fun i => (D i).normalized)
  exact ⟨⟨v,D,u,fun i => unchanged e (D i)⟩,fun _ => rfl⟩

def Strip (d : X.allowed) (w : Witness a) (f : I→Plot (Space ι) n) :=
  ∃ T : ℝ, 0≤T ∧ ∀ᶠ i in cofinite, ∀ t z, (f i).val t • z≠z →
    ‖z‖≤T ∧ |⟪(d.val.axis i).vector,z⟫|≤exp (-w.val i)*T

lemma admitted (e : X.reserved=∅) (h : Varying w (fun i => (f i).val)) (b : Strip d w f) :
    ∃ x : X.Entry a n, (X.directionTest a d).active.fits x ∧
      ∀ i, FiniteSlot.ofCompact (f i)=x.slot i := by
  obtain ⟨x,c⟩ := entry e h
  refine ⟨x,(X.direction_iff a d x).mpr ⟨?_,fun i => by rw [←c];exact finite e _⟩,c⟩
  obtain ⟨T,v,k⟩ := b
  change Narrow d ∅ x ((X.modelOf a).base n)
  apply Narrow.receive (W:=w) v zero_lt_one
  filter_upwards [k] with i u
  intro t z l
  rw [←c] at l
  exact ⟨(u t z l).1,deep e _ _,d,Or.inl rfl,(u t z l).2⟩


end HaefligerThurston.Fourier.Root
