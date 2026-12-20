import FiniteDirect.RecoveryLocalCoord
import FiniteDirect.PlaqueChartsToLocal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Local transverse data on one incident facet

An ambient representative for transport to a fixed parameter can be cut
off before the retractions are combined. The triangle law and continuity
are only needed at a coincident pair of parameters over the spatial origin.
-/

noncomputable section
namespace FiniteDirect.Recovery.LocalPatch

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms
open FiniteTransport FiniteTransport.Box Filter
open scoped Topology ContDiff

variable [FiniteDirect.Regularity] {n k : ℕ}

/-- A Cʳ germ on an ambient finite-dimensional space has a global
representative of class Cʳ. -/
lemma global_at {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} {x : V} {g : V → F} (hU : U ∈ 𝓝 x)
    (hg : ContDiffOn ℝ FiniteDirect.order g U) :
    ∃ G : V → F, ContDiff ℝ FiniteDirect.order G ∧ G =ᶠ[𝓝 x] g := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (interior_mem_nhds.mpr hU)
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hb : ContDiff ℝ FiniteDirect.order b := b.contDiff (n := FiniteDirect.order)
  refine ⟨(b : V → ℝ) • g, contDiff_iff_contDiffAt.mpr fun y => ?_, ?_⟩
  · by_cases h : y ∈ Metric.closedBall x r
    · exact hb.contDiffAt.smul (hg.contDiffAt (mem_interior_iff_mem_nhds.mp (hsub h)))
    · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h] with z hz
      have he : b z = 0 := b.zero_of_le_dist (le_of_not_ge fun hd => hz
        (Metric.mem_closedBall.mpr hd))
      change b z • g z = 0
      rw [he, zero_smul]
  · filter_upwards [b.eventuallyEq_one] with z hz
    change b z = 1 at hz
    change b z • g z = g z
    rw [hz, one_smul]

/-- The transverse motion to a fixed point in the facet. -/
lemma representation (v : Cell n k) (a : Δ k) :
    ∃ ψ : Plaque.ChartMap n k, ContDiff ℝ FiniteDirect.order ψ ∧
      ∀ᶠ p : Δ k × Model n in 𝓝 (a,0), ψ (p.1.val,p.2) = rep v p.1 a p.2 := by
  obtain ⟨φ,ψ,d⟩ := (valid v).chart a 0 (Set.mem_singleton _)
  obtain ⟨U,hU,g,hg,he⟩ := d.regular
  obtain ⟨G,hG,hagree⟩ := global_at hU hg
  let e : Parameters k × Model n → Parameters k × Parameters k × Model n :=
    fun p => (p.1,a.val,p.2)
  have de : ContDiff ℝ FiniteDirect.order e :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  let j (p : Δ k × Model n) := (p.1.val,a.val,p.2)
  have hj : Continuous j := by fun_prop
  refine ⟨G ∘ e, hG.comp de, ?_⟩
  have ht : Tendsto j (𝓝 (a,0)) (𝓝 (a.val,a.val,0)) := hj.tendsto _
  filter_upwards [ht.eventually hagree,ht.eventually (eventually_mem_set.mpr hU)]
    with p hp hmem
  exact hp.trans (he p.1 a p.2 hmem)

/-- Transport tends to the spatial center on the parameter diagonal. -/
lemma travel (v : Cell n k) (a : Δ k) :
    Tendsto (fun p : Δ k × Δ k × Model n => rep v p.1 p.2.1 p.2.2)
      (𝓝 (a,a,0)) (𝓝 0) := by
  obtain ⟨φ,ψ,d⟩ := (valid v).chart a 0 (Set.mem_singleton _)
  have hp := tendsto_id (α := Δ k × Δ k × E n) (x := 𝓝 (a,a,0))
  have hφ := d.tendsto_phi hp.fst_nhds hp.snd_nhds.snd_nhds
  exact (d.tendsto_psi hp.snd_nhds.fst_nhds hφ).congr' (d.transport.mono fun _ h => h.symm)

/-- Identity of germs, with the spatial variable allowed to move. -/
lemma diagonal (v : Cell n k) (a : Δ k) : rep v a a =ᶠ[𝓝 0] id := by
  obtain ⟨φ,ψ,d⟩ := (valid v).chart a 0 (Set.mem_singleton _)
  filter_upwards [d.transport_along (tendsto_const_nhds (x:=a)) tendsto_const_nhds
      (tendsto_id (x:=𝓝 (0:Model n))),
    d.inverse_along tendsto_const_nhds (tendsto_id (x:=𝓝 (0:Model n)))] with x he hi
  exact he.trans hi.2

lemma triangle (v : Cell n k) (a : Δ k) :
    ∀ᶠ p : Δ k × Δ k × Model n in 𝓝 (a,a,0),
      rep v p.2.1 a (rep v p.1 p.2.1 p.2.2) = rep v p.1 a p.2.2 := by
  obtain ⟨φ,ψ,d⟩ := (valid v).chart a 0 (Set.mem_singleton _)
  have h : Continuous (fun p : Δ k × Δ k × Model n => (p.1,p.2.1,a,p.2.2)) := by fun_prop
  exact (h.tendsto (a,a,0)).eventually d.flat

/-- At an incident facet the prescribed function agrees with transport to
the common center on an entire relative neighborhood. -/
def Fits (u : Fin (k+2) → Cell n k) (Φ : View n k) (i : Fin (k+2)) (a : Δ k) : Prop :=
  ∀ᶠ p : Δ k × Model n in 𝓝 (a,0),
    Φ ((facePoint i p.1).val.val,p.2) = rep (u i) p.1 a p.2

end FiniteDirect.Recovery.LocalPatch
