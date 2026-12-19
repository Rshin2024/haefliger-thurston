import FullSlotIntersection
import FullSlotMaskMarks

/-!
# The direction subcomplex by actual slot representatives

A normalized compact slot family with a rapid joint displacement in
the affine frame and uniform cofinite strip support is an actual
simultaneous label in the prescribed direction.
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Stage
open Filter Set Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Graph Graph.Color
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ}
  (X : Stage ι I) (a : Weight I) (u : X.allowed)

abbrev stratum := (X.cells.layers X.coordinates u a).patch ∅

def actual (X : Stage ι I) (f : I → FiniteSlot.Plot (Space ι) n) (i : I) (t : Point n) :=
  observation X.tag ((f i).val t)

def activeData (f : I → FiniteSlot.Plot (Space ι) n) : Prop :=
  (∀ i, FiniteSlot.Inner X.room.total (f i)) ∧
  ∃ w : Witness a, Extension w (fun i t z => X.actual f i t z - z) ∧
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ i in cofinite, ∀ t, ∀ z ∉ (X.stratum a u).area.zone w R i,
      X.actual f i t z = z

lemma data {x : X.Entry a n} (h : (X.directionTest a u).active.fits x) :
    X.activeData a u x.slot := by
  obtain ⟨⟨f,g,hf,hg,v,R,hr,hs⟩,hi⟩ := (X.direction_iff a u x).mp h
  obtain ⟨w,d,hd⟩ := x.germ.good
  have he : Extension w (fun i t z => X.actual x.slot i t z - z) := by
    apply hd.1.congr
    have e : Represents (fun t => (x.germ.val t).val) (fun i t z => z+d i t z) := hd.2
    filter_upwards [e.uniform (X.reads_spec a x)] with i h
    funext t z
    have q := congrFun (h t) z
    change d i t z = X.reads a x i t z - z
    rw [← q,add_sub_cancel_left]
  refine ⟨hi,_,he.relax (w.left v),R,hr,?_⟩
  have h₀ : Represents (fun t => (((X.model a).model.base n).val t).val) (fun _ _ z => z) :=
    fun _ => Describes.one _ _
  filter_upwards [hs,hf.uniform (X.reads_spec a x),hg.uniform h₀] with i hx hp hq
  intro t z hz
  have e := hx t z (fun e => hz ((X.stratum a u).area.grow (w.right v) hr le_rfl _ e))
  rw [hp,hq] at e
  exact e

lemma entry {f : I → FiniteSlot.Plot (Space ι) n} (h : X.activeData a u f) :
    ∃ x : X.Entry a n, (X.directionTest a u).active.fits x ∧ x.slot = f := by
  obtain ⟨hi,w,hd,R,hr,hs⟩ := h
  choose g hg using fun t => Slit.observe (v:=fun i t z => X.actual f i t z) hd t
  have he : Represents g (fun i t z => X.actual f i t z) := hg
  have h₀ : Represents (fun _ : Choice I n => (1 : ambient a (Ports X.tag))) (fun _ _ z => z) :=
    fun _ => Describes.one _ _
  have hmark (t : Choice I n) : g t ∈ (X.stratum a u).mark := by
    have m := ((h₀.marked he _ (X.stratum a u).grow).mpr
      ⟨w,R,hr,hs.mono (fun _ h t z e => (h t z e).symm)⟩) t
    rw [inv_one,one_mul] at m
    exact m
  have hv (t) : g t ∈ (X.model a).val :=
    X.cells.within X.coordinates u a (defaultWidth I X.tag) ∅ (hmark t)
  let y : (X.model a).Plot n := {
    val t := ⟨g t,hv t⟩
    good := by
      refine ⟨w,_,hd,?_⟩
      intro t
      exact (he t).congr (Eventually.of_forall fun _ _ => (add_sub_cancel ..).symm)
    based := by
      apply Subtype.ext
      apply (he (fun _ => last n)).unique
      apply (Describes.one a _).congr
      refine Eventually.of_forall ?_
      intro i z
      change z = observation X.tag ((f i).val (last n)) z
      rw [(f i).based]
      exact ((frame X.tag).apply_symm_apply z).symm }
  have ok (i) : (FiniteSlot.periodic ((X.full a).seam i)).fits (f i) := by
    let P := FiniteSlot.Exterior.seams _ ((X.full a).seam i) ((X.full a).apart i)
    exact P.transfer ((FiniteSlot.Look.equiv _).symm (hi i).exterior) (P.base n)
  let x : X.Entry a n := ⟨y,f,he,ok⟩
  exact ⟨x,(X.direction_iff a u x).mpr
    ⟨⟨_,_,he,h₀,w,R,hr,hs⟩,hi⟩,rfl⟩

end HaefligerThurston.Fourier.Vertical.Stage
