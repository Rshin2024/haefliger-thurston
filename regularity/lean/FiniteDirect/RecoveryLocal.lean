import FiniteDirect.RecoveryLocalPatch

/-! # A common local transverse coordinate near every boundary point

Fitting the motion to the center gives the local first integral by the
triangle law. Compactness of each facet transports this assertion to an
open neighborhood in the full boundary. At its center the transverse
coordinate has the identity germ, so its spatial derivative stays invertible
after shrinking the neighborhood.
-/

noncomputable section
namespace FiniteDirect.Recovery

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms
open FiniteTransport FiniteTransport.Box Filter
open scoped Topology ContDiff

variable {n k : ℕ}

namespace LocalPatch

/-- A condition holding near every lift of x holds at every lift of each
nearby point. This also removes facets that do not meet x. -/
lemma all_lifts {i : Fin (k+2)} {x : Edge k} {P : Δ k → Prop}
    (h : ∀ a, facePoint i a = x → ∀ᶠ b in 𝓝 a, P b) :
    ∀ᶠ y in 𝓝 x, ∀ b, facePoint i b = y → P b := by
  let bad : Set (Δ k) := {b | ¬ P b}
  have hc : IsClosed (facePoint i '' closure bad) :=
    (isClosed_closure.isCompact.image (face_cont i)).isClosed
  have hn : x ∉ facePoint i '' closure bad := by
    rintro ⟨a,ha,e⟩
    apply mem_closure_iff_frequently.mp ha
    exact (h a e).mono fun b hb hbad => hbad hb
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy b e
  by_contra hb
  exact hy ⟨b,subset_closure (show b ∈ bad from hb),e⟩

variable [FiniteDirect.Regularity] {u : Fin (k+2) → Cell n k}
    {i : Fin (k+2)} {Φ : View n k} {a : Δ k} {x : Edge k}

/-- First-integral equation on a single facet at one center. -/
def ReadAt (u : Fin (k+2) → Cell n k) (Φ : View n k) (i : Fin (k+2)) (a : Δ k) : Prop :=
  ∀ᶠ p : Δ k × Δ k × Model n in 𝓝 (a,a,0),
    Φ ((facePoint i p.2.1).val.val, rep (u i) p.1 p.2.1 p.2.2) =
      Φ ((facePoint i p.1).val.val,p.2.2)

lemma Fits.read (hf : Fits u Φ i a) : ReadAt u Φ i a := by
  have hp := tendsto_id (α := Δ k × Δ k × Model n) (x := 𝓝 (a,a,0))
  have hs := hp.fst_nhds.prodMk_nhds hp.snd_nhds.snd_nhds
  have ht := hp.snd_nhds.fst_nhds.prodMk_nhds (travel (u i) a)
  filter_upwards [hs.eventually hf, ht.eventually hf, triangle (u i) a] with p h₁ h₂ h₃
  exact h₂.trans (h₃.trans h₁.symm)

lemma ReadAt.near (hr : ReadAt u Φ i a) :
    ∀ᶠ b in 𝓝 a, ReadAt u Φ i b := by
  have hc : Continuous (fun b : Δ k => (b,b,(0:Model n))) :=
    continuous_id.prodMk (continuous_id.prodMk continuous_const)
  exact (hc.tendsto a).eventually (eventually_eventually_nhds.mpr hr)

lemma reads_near
    (hf : ∀ (i : Fin (k+2)) (a : Δ k), facePoint i a = x → Fits u Φ i a) :
    ∀ᶠ y in 𝓝 x, Reads u Φ y := by
  change ∀ᶠ y in 𝓝 x, ∀ i a, facePoint i a = y → ReadAt u Φ i a
  exact eventually_all.mpr fun i => all_lifts fun a ha => (hf i a ha).read.near

lemma center_identity
    (hf : ∀ (i : Fin (k+2)) (a : Δ k), facePoint i a = x → Fits u Φ i a) :
    (fun z => Φ (x.val.val,z)) =ᶠ[𝓝 0] id := by
  obtain ⟨i,a,ha⟩ := has_face x
  have hc : Continuous (fun z : Model n => (a,z)) := continuous_const.prodMk continuous_id
  filter_upwards [(hc.tendsto 0).eventually (hf i a ha), diagonal (u i) a] with z hz hdiag
  rw [←ha]
  exact hz.trans hdiag

/-- Joint regularity of order at least one implies continuity in the
boundary parameter of the spatial derivative at zero. -/
lemma spatial_cont (hΦ : ContDiff ℝ FiniteDirect.order Φ) :
    Continuous (fun y : Edge k => fderiv ℝ (fun z => Φ (y.val.val,z)) 0) := by
  let J := ContinuousLinearMap.inr ℝ (Parameters (k+1)) (Model n)
  let p (y : Edge k) := (y.val.val,(0:Model n))
  have hp : Continuous p := continuous_subtype_val.subtype_val.prodMk continuous_const
  have hd := (hΦ.continuous_fderiv (by simp)).comp hp
  refine (hd.clm_comp (continuous_const (y:=J))).congr fun y => ?_
  exact ((hΦ.differentiable (by simp) (p y)).hasFDerivAt.comp 0
    (f := fun z => (y.val.val,z)) (hasFDerivAt_prodMk_right (𝕜:=ℝ) y.val.val 0)).fderiv.symm

lemma units_near (hΦ : ContDiff ℝ FiniteDirect.order Φ)
    (he : (fun z => Φ (x.val.val,z)) =ᶠ[𝓝 0] id) :
    ∀ᶠ y in 𝓝 x, IsUnit (fderiv ℝ (fun z => Φ (y.val.val,z)) 0) := by
  have h₀ : fderiv ℝ (fun z => Φ (x.val.val,z)) 0 = 1 := he.fderiv_eq.trans fderiv_id
  have hu : IsUnit (fderiv ℝ (fun z => Φ (x.val.val,z)) 0) := h₀.symm ▸ isUnit_one
  exact (spatial_cont hΦ).continuousAt.eventually (Units.isOpen.eventually_mem hu)

end LocalPatch

variable [FiniteDirect.Regularity] {u : Fin (k+2) → Cell n k}

/-- A local reader normalized to the identity germ at its center. -/
theorem local_read_identity (h : Matches u) (x : Edge k) :
    ∃ d : LocalRead u x, (fun z => d.φ (x.val.val,z)) =ᶠ[𝓝 0] id := by
  obtain ⟨Φ,hΦ,hfit⟩ := LocalPatch.extend_faces h x
  have he := LocalPatch.center_identity hfit
  exact ⟨⟨Φ,hΦ,(LocalPatch.reads_near hfit).and (LocalPatch.units_near hΦ he)⟩,he⟩

/-- Compatible boundary germs have a common local reader at each boundary
point, also when k = 0. -/
theorem local_read (h : Matches u) (x : Edge k) : Nonempty (LocalRead u x) := by
  obtain ⟨d,-⟩ := local_read_identity h x
  exact ⟨d⟩

end FiniteDirect.Recovery
