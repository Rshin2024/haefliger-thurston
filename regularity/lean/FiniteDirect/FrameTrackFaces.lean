import FiniteDirect.Order
import FiniteDirect.FrameTrackGlue

/-! A single Cʳ family supplies transport germs on every parameter face. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Above
open scoped Topology ContDiff
open Hur.SphereGlue Filter Set Front
open FiniteTransport (Parameters)
open FiniteTransport.Box (unitRegion)

variable {n m k : ℕ} {d : FramedCover n m (Edge k)} {h : Thick d}
    {i j : IX m} {x : Edge k} {z : Model n}


open FiniteTransport (Data Δ)
open FiniteTransport.Plaque
open FiniteTransport.Box (chart_of_reading)

namespace Thick
variable (h : Thick d) {T : ArrowFn k n}

def side (T : ArrowFn k n) (r : Fin (k+2)) : Data n k :=
  fun a b z => T (facet r a,facet r b,z)

lemma on_side (r : Fin (k+2)) (a : Δ k) (hz : z ∈ (unitRegion n).K)
    (ht : Carries h (facet r a) z T) :
    ChartAt (side T r) a z := by
  obtain ⟨i,hi⟩ := d.exists_active (facet r a)
  have hw := d.active _ i hi
  obtain ⟨f,hs,he⟩ := h.smooth i _ hw z hz
  let L : Parameters k →ₗ[ℝ] Parameters (k+1) := FunOnFinite.linearMap ℝ ℝ r.succAbove
  let V (p : Parameters k × Model n) := (L p.1,p.2)
  have hv : ContDiff ℝ FiniteDirect.order V :=
    ((L.toContinuousLinearMap.contDiff).comp contDiff_fst).prodMk contDiff_snd
  let F := f ∘ V
  have hF : ∀ᶠ p in 𝓝 (a.val,z), ContDiffAt ℝ FiniteDirect.order F p := by
    have q : ∀ᶠ y in 𝓝 (V (a.val,z)), ContDiffAt ℝ FiniteDirect.order f y := hs
    filter_upwards [(hv.continuous.tendsto _).eventually q] with p hp
    exact hp.comp _ hv.contDiffAt
  have hsame : (fun y => F (a.val,y)) =ᶠ[𝓝 z] h.fn i (facet r a) :=
    (((continuous_const (y:=facet r a)).prodMk continuous_id).tendsto z).eventually he
  have hu : IsUnit (fderiv ℝ (fun y => F (a.val,y)) z) :=
    (hsame.fderiv_eq (𝕜:=ℝ)).symm ▸ h.invertible i _ hw z hz
  let G (p : Δ k × Δ k × Model n) := (facet r p.1,facet r p.2.1,p.2.2)
  have hg : Continuous G :=
    ((facet r).continuous.comp continuous_fst).prodMk
      (((facet r).continuous.comp continuous_snd.fst).prodMk continuous_snd.snd)
  have ht₀ := hg.tendsto (a,a,z)
  have ht₁ := ht.tends.comp ht₀
  apply chart_of_reading hF hu ht₁
  have hl := (ht₀.fst_nhds.prodMk_nhds ht₀.snd_nhds.snd_nhds).eventually he
  have hr := (ht₀.snd_nhds.fst_nhds.prodMk_nhds ht₁).eventually he
  filter_upwards [hl,hr,ht₀.eventually (ht.all i hw)] with p h₁ h₂ h₃
  exact h₂.trans (h₃.trans h₁.symm)

theorem transport : Nonempty (Transport h) := by
  obtain ⟨T,hT⟩ := h.glue
  exact ⟨⟨fun x y z => T (x,y,z),
    fun r => ⟨fun a z hz => h.on_side r a hz (hT _ _ hz),fun _ _ he => False.elim he⟩,
    fun i x hi z hz => (hT x z hz).all i hi⟩⟩

#print axioms transport
end Thick

end FiniteOrderTools.FiniteGerms.Above
