import FiniteDirect.Order
import FiniteDirect.AboveRead
import FiniteDirect.AboveBridge
import FiniteDirect.AboveThickRead

/-!
# The spatial cycle carried by a thickened sphere

The local coordinates of the thickening represent the original framed
point and transform by the same transport as the sampled coordinates.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Above
open Hur SphereGlue Strip Filter
open FiniteTransport.Box (Valid unitRegion obj ofData pull_ofData restrictData Germ)
open scoped Topology ContDiff unitInterval

variable {n m k : ℕ} {d : FramedCover n m (Edge k)}

namespace Thick
variable (h : Thick d)

lemma local_fn (i : IX m) (x : Edge k) (hx : x ∈ d.U i) : Local (h.fn i x) := by
  apply local_of_unit _ (h.invertible i x hx 0 (origin_in n))
  obtain ⟨g,hg,e⟩ := h.smooth i x hx 0 (origin_in n)
  have he : (fun v => g (x.val.val,v)) =ᶠ[𝓝 (0 : Model n)] h.fn i x :=
    ((continuous_const.prodMk continuous_id).tendsto (0:Model n)).eventually e
  have c : ContDiff ℝ FiniteDirect.order (fun v : Model n => (x.val.val,v)) :=
    contDiff_const.prodMk contDiff_id
  filter_upwards [(c.continuous.tendsto 0).eventually hg,
    eventually_eventually_nhds.mpr he] with v hv he'
  exact (hv.comp v c.contDiffAt).congr_of_eventuallyEq (EventuallyEq.symm he')

lemma derivative_fn (i : IX m) (x : Edge k) (hx : x ∈ d.U i) :
    fderiv ℝ (h.fn i x) 0 = (d.M i x * h.base⁻¹).val := by
  rw [Units.val_mul,← h.frame i x hx,mul_assoc,Units.mul_inv,mul_one]

lemma ratio_fn (i j : IX m) (x : Edge k) (hi : x ∈ d.U i) (hj : x ∈ d.U j) :
    ratio (h.fn i x) (h.fn j x) = d.a i j x := by
  obtain ⟨g,hg,e,hs,he⟩ := h.overlap i j x hi hj 0 (origin_in n)
  have eq : (g.map ∘ h.fn i x) =ᶠ[𝓝 0] h.fn j x :=
    ((continuous_const.prodMk continuous_id).tendsto (0:Model n)).eventually he
  exact ((h.local_fn i x hi).ratio_at (h.local_fn j x hj) g hs eq).trans
    ((germ_eq.mpr ⟨h.value i x hi,EventuallyEq.rfl⟩).trans e.symm)

lemma rooted_eq (x : Edge k) :
    (rooted h.base (fun i => h.fn i x)).point (d.w x) = d.realize x := by
  symm
  apply d.realize_eq
  constructor
  · intro i hi
    have hx := d.active x i hi
    have hl := h.local_fn i x hx
    refine ⟨hl.tip_eq.trans (h.value i x hx),?_⟩
    apply Units.ext
    change (derivative (pin (h.fn i x))).val * h.base.val = (d.M i x).val
    rw [hl.derivative_eq,h.frame i x hx]
  · exact fun i j hi hj => h.ratio_fn i j x (d.active x i hi) (d.active x j hj)

end Thick

namespace Transport
variable {h : Thick d} (p : Transport h)

lemma compatible (i : IX m) : Compatible p.T (d.U i) (h.fn i) where
  localAt := h.local_fn i
  target x hx := by
    apply ((d.cv i).continuousAt ((d.isOpen i).mem_nhds hx)).congr_of_eventuallyEq
    filter_upwards [(d.isOpen i).mem_nhds hx] with y hy
    exact h.value _ _ hy
  linear x hx := by
    have c := ((d.cM i).continuousAt ((d.isOpen i).mem_nhds hx)).mul
      (continuousAt_const (y:=h.base⁻¹))
    apply (Units.continuous_val.continuousAt.comp c).congr_of_eventuallyEq
    filter_upwards [(d.isOpen i).mem_nhds hx] with y hy
    exact h.derivative_fn _ _ hy
  carries x hx := by
    have c : Continuous (fun q : Edge k × Model n => (q.1,x,q.2)) := by fun_prop
    have e := (c.tendsto (x,0)).eventually (p.carries i x hx 0 (origin_in n))
    rw [nhds_prod_eq] at e
    exact e.curry

abbrev side (i : Fin (k+2)) : FiniteTransport.Data n k :=
  fun a b => p.T (facet i a) (facet i b)

def label (i : Fin (k+2)) : Germ (unitRegion n) k :=
  ofData _ (p.side i) (p.valid i)

lemma label_cycle {d : FramedCover n m (Edge (k+1))} {h : Thick d} (p : Transport h) :
    (obj (unitRegion n)).d k (sumFaces (obj (unitRegion n)) p.label) = 0 := by
  apply cycle_faces
  intro i j a b e
  have edge : restrictData j.succAbove (p.side i) = restrictData b.succAbove (p.side a) := by
    funext s t
    exact congrArg₂ p.T (ContinuousMap.congr_fun (facet_face i j a b e) s)
      (ContinuousMap.congr_fun (facet_face i j a b e) t)
  change FiniteTransport.Box.pull _ (ofData _ (p.side i) _) =
    FiniteTransport.Box.pull _ (ofData _ (p.side a) _)
  rw [pull_ofData,pull_ofData]
  apply FiniteTransport.Box.ofData_eq.mpr
  rw [edge]
  exact .refl _ _

end Transport
end FiniteOrderTools.FiniteGerms.Above
