import FiniteDirect.Order
import FiniteDirect.FrameTrack

/-! The local inverse formula persists at neighboring points. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Above
open scoped Topology ContDiff
open Hur.SphereGlue Filter Set Front
open FiniteTransport (Parameters)
open FiniteTransport.Box (unitRegion)

variable {n m k : ℕ} {d : FramedCover n m (Edge k)} {h : Thick d}
    {i j : IX m} {x : Edge k} {z : Model n}


namespace Thick
variable (h : Thick d)

lemma chosen {f g : View k n} (hi : x ∈ d.U i) (hz : z ∈ (unitRegion n).K)
    (hg : PairAt f g (loc x) z)
    (he : ∀ᶠ p : Joint k n in 𝓝 (x,z), f (loc p.1,p.2) = h.fn i p.1 p.2) :
    Carries h x z (formula f g) := by
  have s : Tendsto (fun p : Triple k n => (p.1,p.2.2)) (𝓝 (x,x,z)) (𝓝 (x,z)) :=
    (continuous_fst.prodMk continuous_snd.snd).tendsto _
  have l : Tendsto (fun p : Triple k n => loc p.2.1) (𝓝 (x,x,z)) (𝓝 (loc x)) :=
    ((loc_cont _).comp continuous_snd.fst).tendsto _
  have r : Tendsto (fun p : Triple k n => (loc p.1,p.2.2)) (𝓝 (x,x,z)) (𝓝 (loc x,z)) :=
    (((loc_cont _).comp continuous_fst).prodMk continuous_snd.snd).tendsto _
  have u : Tendsto (fun p : Triple k n => (loc p.2.1,f (loc p.1,p.2.2)))
      (𝓝 (x,x,z)) (𝓝 (loc x,f (loc x,z))) :=
    l.prodMk_nhds (hg.smooth.self_of_nhds.continuousAt.tendsto.comp r)
  have t : Tendsto (formula f g) (𝓝 (x,x,z)) (𝓝 z) :=
    by
      have hv := hg.back.self_of_nhds.continuousAt.tendsto.comp u
      rw [hg.cancel] at hv
      exact hv
  have v : Tendsto (fun p : Triple k n => (p.2.1,formula f g p)) (𝓝 (x,x,z)) (𝓝 (x,z)) :=
    (continuous_snd.fst.tendsto _).prodMk_nhds t
  apply h.transport_other hi hz t
  filter_upwards [s.eventually he,v.eventually he,u.eventually hg.right] with p ha hb hc
  exact hb.symm.trans (hc.trans ha)

lemma local_choice (x : Edge k) (z : Model n) (hz : z ∈ (unitRegion n).K) :
    ∃ T : ArrowFn k n, ∀ᶠ p : Joint k n in 𝓝 (x,z),
      p.2 ∈ (unitRegion n).K → Carries h p.1 p.2 T := by
  obtain ⟨i,hi⟩ := d.exists_active x
  have ha := d.active x i hi
  obtain ⟨f,g,hg,he⟩ := h.view_inverse ha hz
  have hm : Continuous (fun p : Joint k n => (loc p.1,p.2)) :=
    ((loc_cont _).comp continuous_fst).prodMk continuous_snd
  refine ⟨formula f g,?_⟩
  filter_upwards [(hm.tendsto (x,z)).eventually hg.near,eventually_eventually_nhds.mpr he,
    continuousAt_fst.eventually ((d.isOpen i).eventually_mem ha)] with p hp hq hr
  exact fun w => h.chosen hr w hp hq

end Thick

lemma Carries.congr {T U : ArrowFn k n}
    (ht : Carries h x z T) (e : T =ᶠ[𝓝 (x,x,z)] U) : Carries h x z U := by
  refine ⟨ht.tends.congr' e,fun a ha => ?_⟩
  filter_upwards [e,ht.all a ha] with p hp he
  rwa [←hp]


end FiniteOrderTools.FiniteGerms.Above
