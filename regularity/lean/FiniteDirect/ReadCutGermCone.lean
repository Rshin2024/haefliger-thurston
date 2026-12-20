import FiniteDirect.Order
import FiniteDirect.FastConeBase
import FiniteDirect.FrameInverse
import FiniteDirect.GermSheets

/-!
# Local coordinate formulas give a continuous cone of germs

Invertibility comes from the frame equation. For nearby parameters one
fixed chart represents the moving germs, which proves continuity for the
étalé topology even when the formulas themselves vary away from the germs.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Fast
open scoped Topology ContDiff Classical
open Filter

variable {n m : ℕ} {X : Type} [TopologicalSpace X]

/-- The formulas are only required on each of the indicated open sets.
The overlap identity is equality on a neighborhood of the source. -/
structure Coordinates (d : FramedCover n m X) (r : C(X,Model n))
    (M : C(X,FiniteGerms.GL (Model n))) (t : IX m → X → Model n → Model n) : Prop where
  smooth : ∀ i x, x ∈ d.U i → ∀ᶠ z in 𝓝 (r x), ContDiffAt ℝ FiniteDirect.order (t i x) z
  fixed : ∀ i x, x ∈ d.U i → ∀ᶠ y in 𝓝 x, t i x =ᶠ[𝓝 (r y)] t i y
  value : ∀ i x, x ∈ d.U i → t i x (r x) = d.v i x
  frame : ∀ i x, x ∈ d.U i → fderiv ℝ (t i x) (r x) * (M x).val = (d.M i x).val
  overlap : ∀ i j x, x ∈ d.U i → x ∈ d.U j →
    ∃ (g : Chart (Model n)) (h : d.v i x ∈ g.map.source),
      d.a i j x = germ g (d.v i x) h ∧ (g.map ∘ t i x) =ᶠ[𝓝 (r x)] t j x

namespace Coordinates
variable {d : FramedCover n m X} {r : C(X,Model n)}
    {M : C(X,FiniteGerms.GL (Model n))} {t : IX m → X → Model n → Model n}
    (C : Coordinates d r M t)

include C in
lemma chart (i : IX m) (x : X) (h : x ∈ d.U i) :
    ∃ c : Chart (Model n), r x ∈ c.map.source ∧ (c.map : Model n → Model n) = t i x := by
  apply Front.chart_of_unit (C.smooth i x h)
  refine ⟨d.M i x * (M x)⁻¹,?_⟩
  rw [Units.val_mul,← C.frame i x h,mul_assoc,Units.mul_inv,mul_one]

def spoke (i : IX m) (x : X) : Arrow (Model n) :=
  if h : x ∈ d.U i then
    germ (C.chart i x h).choose (r x) (C.chart i x h).choose_spec.1
  else unit (r x)

lemma spoke_at (i : IX m) (x : X) (h : x ∈ d.U i)
    (c : Chart (Model n)) (hc : r x ∈ c.map.source)
    (e : (c.map : Model n → Model n) =ᶠ[𝓝 (r x)] t i x) :
    C.spoke i x = germ c (r x) hc := by
  rw [spoke,dite_eq_left h]
  refine germ_eq.mpr ⟨rfl,?_⟩
  rw [(C.chart i x h).choose_spec.2]
  exact e.symm

lemma source (i : IX m) (x : X) : src (C.spoke i x) = r x := by
  unfold spoke
  split <;> rfl

lemma continuous (i : IX m) : ContinuousOn (C.spoke i) (d.U i) := by
  intro x hx
  obtain ⟨c,hc,e⟩ := C.chart i x hx
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_of_sheet c
  · have he : src ∘ C.spoke i = r := funext (C.source i)
    rw [he]
    exact r.continuous.continuousAt
  · filter_upwards [(d.isOpen i).mem_nhds hx,C.fixed i x hx,
      r.continuous.continuousAt.preimage_mem_nhds (c.map.open_source.mem_nhds hc)] with y hy eq mem
    have hs : src (C.spoke i y) ∈ c.map.source := (C.source i y).symm ▸ mem
    refine ⟨hs,?_⟩
    exact (C.spoke_at i y hy c mem (by rw [e]; exact eq)).trans
      (germ_eq.mpr ⟨(C.source i y).symm,EventuallyEq.rfl⟩)

lemma target (i : IX m) (x : X) (h : x ∈ d.U i) : tgt (C.spoke i x) = d.v i x := by
  obtain ⟨c,hc,e⟩ := C.chart i x h
  rw [C.spoke_at i x h c hc (by rw [e]),tgt_germ,e,C.value i x h]

lemma derivative_eq (i : IX m) (x : X) (h : x ∈ d.U i) :
    derivative (C.spoke i x) * M x = d.M i x := by
  obtain ⟨c,hc,e⟩ := C.chart i x h
  apply Units.ext
  rw [C.spoke_at i x h c hc (by rw [e]),Units.val_mul,derivative_germ,e,C.frame i x h]

lemma product (i j : IX m) (x : X) (hi : x ∈ d.U i) (hj : x ∈ d.U j) :
    RepresentsProduct (C.spoke i x) (d.a i j x) (C.spoke j x) := by
  obtain ⟨c,hc,e⟩ := C.chart i x hi
  obtain ⟨g,hg,ha,hs⟩ := C.overlap i j x hi hj
  have ev : c.map (r x) = d.v i x := by rw [e,C.value i x hi]
  have hv : c.map (r x) ∈ g.map.source := ev.symm ▸ hg
  refine ⟨c,g,r x,hc,hv,C.spoke_at i x hi c hc (by rw [e]),?_,?_⟩
  · exact ha.trans (germ_eq.mpr ⟨ev.symm,EventuallyEq.rfl⟩)
  · apply C.spoke_at j x hj
    change (g.map ∘ c.map) =ᶠ[𝓝 (r x)] t j x
    rw [e]
    exact hs

def cone : Cone d r M where
  h := C.spoke
  cont := C.continuous
  source i x _ := C.source i x
  target := C.target
  frame := C.derivative_eq
  product := C.product

include C in
theorem nonempty : Nonempty (Cone d r M) := ⟨C.cone⟩

end Coordinates
end FiniteOrderTools.FiniteGerms.Fast
