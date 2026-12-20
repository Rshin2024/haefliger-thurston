import FiniteDirect.Recovery
import FiniteDirect.AboveRegular

/-!
# A common neighborhood for all incident boundary faces

The compact projection is made before taking a spatial germ. Its
conclusion is a neighborhood in the product of the boundary and the
spatial model, so the parameter and the spatial point may vary together.
-/

noncomputable section
namespace FiniteDirect.Recovery.Boundary

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff

/-- Exclude the projection of the closed bad locus in a compact parameter.
The statement does not require the tested property to be open. -/
theorem compact_test {A X Z : Type} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Z]
    {f : A → X} (hf : Continuous f) (x : X) (z : Z) (P : X × Z → Prop)
    (h : ∀ a, f a = x → ∀ᶠ q : A × Z in 𝓝 (a,z), P (f q.1,q.2)) :
    ∀ᶠ p : X × Z in 𝓝 (x,z), ∀ a, f a = p.1 → P p := by
  let V : Set (A × Z) := interior {q | P (f q.1,q.2)}
  let D : Set ((X × Z) × A) := {w | f w.2 = w.1.1 ∧ (w.2,w.1.2) ∉ V}
  have hd : IsClosed D :=
    (isClosed_eq (hf.comp continuous_snd) continuous_fst.fst).inter
      (isOpen_interior.isClosed_compl.preimage (continuous_snd.prodMk continuous_fst.snd))
  have ho := (isClosedMap_fst_of_compactSpace D hd).isOpen_compl
  have hx : (x,z) ∈ (Prod.fst '' D)ᶜ := by
    rintro ⟨⟨⟨x',z'⟩,a⟩,⟨ha,hv⟩,e⟩
    change (x',z') = (x,z) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact hv (mem_interior_iff_mem_nhds.mpr (h a ha))
  filter_upwards [ho.mem_nhds hx] with p hp
  intro a ha
  have hv : (a,p.2) ∈ V := by
    by_contra hn
    exact hp ⟨(p,a),⟨ha,hn⟩,rfl⟩
  have hv' : (a,p.2) ∈ {q : A × Z | P (f q.1,q.2)} := interior_subset hv
  change P (f a,p.2) at hv'
  rwa [ha,Prod.mk.eta] at hv'

variable {n k : ℕ}

/-- The full boundary germ is detected by the germs on the individual
facets. Every facet is tested at every representative of the center. -/
theorem face_test (x : Edge k) (P : Edge k × Model n → Prop)
    (h : ∀ i (a : Δ k), facePoint i a = x →
      ∀ᶠ q : Δ k × Model n in 𝓝 (a,0), P (facePoint i q.1,q.2)) :
    ∀ᶠ q in 𝓝 (x,0), P q := by
  have he : ∀ᶠ q : Edge k × Model n in 𝓝 (x,0), ∀ i (a : Δ k),
      facePoint i a = q.1 → P q := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (facePoint i) :=
      (cover k).continuous.comp (continuous_const.prodMk continuous_id)
    exact compact_test hc x 0 P (h i)
  filter_upwards [he] with q hq
  obtain ⟨⟨i,a⟩,ha⟩ := (cover_quotient k).surjective q.1
  exact hq i a ha

variable [FiniteDirect.Regularity] {u : Fin (k+2) → Cell n k}

/-- In a chosen facet the incoming coordinate tends to zero in the
joint variables. Its value at the center follows from the plaque law. -/
theorem diagonal (v : Cell n k) (a : Δ k) :
    Tendsto (fun p : Δ k × Model n => rep v p.1 a p.2) (𝓝 (a,0)) (𝓝 0) := by
  obtain ⟨φ,ψ,h⟩ := (Box.valid v).chart a 0 (by simp [center])
  let p := fun y : Δ k × Model n => (y.1,a,y.2)
  have hp : Continuous p := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hc : ContinuousAt (Above.raw (rep v)) (p (a,0)) := Above.raw_cont h.regular
  have he : Above.raw (rep v) (p (a,0)) = 0 := h.identity
  have hd := (hc.comp (f:=p) (x:=(a,0)) hp.continuousAt).tendsto
  rw [Function.comp_apply,he] at hd
  exact hd

def coord (φ : View n k) (x : Edge k) : Above.Coord n :=
  fun z => φ (x.val.val,z)

/-- A specified fixed map identifying the two germs at x keeps identifying
them on a joint neighborhood if both coordinates read the same motions. -/
theorem fixed_change {φ ψ : View n k} {x : Edge k}
    (hφ : Reads u φ x) (hψ : Reads u ψ x) (g : Model n → Model n)
    (he : g ∘ coord φ x =ᶠ[𝓝 0] coord ψ x) :
    ∀ᶠ p : Edge k × Model n in 𝓝 (x,0), g (coord φ p.1 p.2) = coord ψ p.1 p.2 := by
  apply face_test
  intro i a ha
  let q := fun p : Δ k × Model n => (p.1,a,p.2)
  have hq : Continuous q := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hv := (hq.tendsto (a,0)).eventually (hφ i a ha)
  have hw := (hq.tendsto (a,0)).eventually (hψ i a ha)
  have hg := (diagonal (u i) a).eventually he
  filter_upwards [hv,hw,hg] with p av aw ag
  change coord φ (facePoint i a) (rep (u i) p.1 a p.2) = coord φ (facePoint i p.1) p.2 at av
  change coord ψ (facePoint i a) (rep (u i) p.1 a p.2) = coord ψ (facePoint i p.1) p.2 at aw
  rw [ha] at av aw
  exact (congrArg g av.symm).trans (ag.trans aw)

end FiniteDirect.Recovery.Boundary
