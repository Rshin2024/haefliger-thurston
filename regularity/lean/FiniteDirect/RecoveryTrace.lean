import FiniteDirect.RecoveryTracePick

/-! # Restricting a matched disk atlas to active boundary germs -/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteDirect.Recovery
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff

variable {n m k l : ℕ} {d : FramedCover n m (Edge k)} {D : FramedCover n l (Disk k)}
    {u : Fin (k+2) → Cell n k}

omit [FiniteDirect.Regularity] in
lemma trace_face_cont (i : Fin (k+2)) :
    Continuous (fun a : Δ k => (facePoint i a).val.val) :=
  (DiskMatch.boundary_cont k).comp ((cover k).continuous.comp
    (continuous_const.prodMk continuous_id))

/-- Equality on a whole parameter neighborhood preserves both occurrences
of the chart in the face restriction, including the transported argument. -/
lemma Reads.transfer {φ ψ : View n k} {x : Edge k} (r : Reads u φ x)
    (e : ∀ᶠ y in 𝓝 x.val.val, ∀ z, ψ (y,z) = φ (y,z)) : Reads u ψ x := by
  intro i a h
  subst x
  let fromPt := fun p : Δ k × Δ k × Model n => (facePoint i p.1).val.val
  let toPt := fun p : Δ k × Δ k × Model n => (facePoint i p.2.1).val.val
  have f : Continuous fromPt := (trace_face_cont i).comp continuous_fst
  have g : Continuous toPt := (trace_face_cont i).comp (continuous_fst.comp continuous_snd)
  filter_upwards [r i a rfl,(f.tendsto (a,a,0)).eventually e,
    (g.tendsto (a,a,0)).eventually e] with p hp h₁ h₂
  exact (h₂ _).trans (hp.trans (h₁ _).symm)

lemma DiskMatch.shows (h : DiskMatch d D) {a c : IX l} {x : Edge k}
    (ha : x.val ∈ D.U a) (hc : x.val ∈ D.U c) {g : Chart (Model n)}
    (hs : Shows (D.pull (here k)) a c g x) :
    Shows d (h.pick a x) (h.pick c x) g x := by
  change (∃ t : D.v a x.val ∈ g.map.source, D.a a c x.val = germ g (D.v a x.val) t) at hs
  rw [h.value a x ha,h.arrow a c x ha hc] at hs
  exact hs

/-- Each buffered boundary point keeps the original first integral, its
frame and all transition germs, even where several facets meet. -/
theorem disk_trace (t : Trace u d d.U) (h : DiskMatch d D) (b : Buffer D) :
    Nonempty (DiskTrace u D b) := by
  choose F smooth agree using h.view b t
  refine ⟨⟨F,smooth,?_,?_,?_,?_⟩⟩
  · intro a x hx
    exact (t.reads _ x (h.active a x (b.inside a hx))).transfer (agree a x hx)
  · intro a x hx
    have ha := b.inside a hx
    exact ((agree a x hx).self_of_nhds 0).trans
      ((t.value _ x (h.active a x ha)).trans (h.value a x ha).symm)
  · intro a x hx
    have ha := b.inside a hx
    have he : (fun z => F a (x.val.val,z)) = (fun z => t.φ (h.pick a x) (x.val.val,z)) :=
      funext (agree a x hx).self_of_nhds
    change fderiv ℝ (fun z => F a (x.val.val,z)) 0 = (D.M a x.val).val
    rw [he, t.frame _ x (h.active a x ha), h.frame a x ha]
  intro a c x hx hy g hs
  have ha := b.inside a hx
  have hc := b.inside c hy
  have hd := t.change _ _ x (h.active a x ha) (h.active c x hc) g (h.shows ha hc hs)
  let proj := fun p : Edge k × Model n => p.1.val.val
  have cp : Continuous proj := (DiskMatch.boundary_cont k).comp continuous_fst
  filter_upwards [hd,(cp.tendsto (x,0)).eventually (agree a x hx),
    (cp.tendsto (x,0)).eventually (agree c x hy)] with p hp hp₁ hp₂
  exact ⟨(hp₁ p.2).symm ▸ hp.1,
    (congrArg g.map (hp₁ p.2)).trans (hp.2.trans (hp₂ p.2).symm)⟩

#print axioms disk_trace

end FiniteDirect.Recovery
