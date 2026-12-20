import FiniteDirect.Order
import FiniteDirect.FrameTrackLocal
import FiniteDirect.PlaqueGluing

/-! One transport near the compact diagonal of the sphere family. -/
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

lemma glue (h : Thick d) :
    ∃ T : ArrowFn k n, ∀ x : Edge k, ∀ z ∈ (unitRegion n).K, Carries h x z T := by
  let _ : CompactSpace (Edge k) := (sphereHomeo k).symm.compactSpace
  let diag (p : Joint k n) : Triple k n := (p.1,p.1,p.2)
  let K := diag '' (univ ×ˢ (unitRegion n).K)
  have hc : IsCompact K := (isCompact_univ.prod (FiniteTransport.Box.unit_compact n)).image
    (show Continuous diag from continuous_fst.prodMk (continuous_fst.prodMk continuous_snd))
  let q (v : ↥K) : Joint k n := (v.val.1,v.val.2.2)
  have hq : Continuous q := by fun_prop
  have hv (v : ↥K) : v.val.2.2 ∈ (unitRegion n).K ∧ diag (q v) = v.val := by
    obtain ⟨p,⟨_,hp⟩,e⟩ := v.property
    change v.val.2.2 ∈ (unitRegion n).K ∧ diag (v.val.1,v.val.2.2) = v.val
    rw [←e]
    exact ⟨hp,rfl⟩
  choose maps hm using fun v : ↥K => h.local_choice (q v).1 (q v).2 (hv v).1
  have hu (v : ↥K) : Carries h (q v).1 (q v).2 (maps v) :=
    (hm v).self_of_nhds (hv v).1
  have he (v : ↥K) : ∀ᶠ w in 𝓝 v, maps v =ᶠ[𝓝 w.val] maps w := by
    filter_upwards [(hq.tendsto v).eventually (hm v)] with w hw
    have hf := h.unique (hv w).1 (hw (hv w).1) (hu w)
    rw [← (hv w).2]
    exact hf
  obtain ⟨T,hT⟩ := FiniteTransport.Plaque.glue_on hc maps he
  refine ⟨T,fun x z hz => ?_⟩
  let v : ↥K := ⟨(x,x,z),(x,z),⟨mem_univ x,hz⟩,rfl⟩
  exact (hu v).congr (hT v).symm
end Thick

end FiniteOrderTools.FiniteGerms.Above
