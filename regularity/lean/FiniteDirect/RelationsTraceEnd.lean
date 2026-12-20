import FiniteDirect.RelationsData
import FiniteDirect.RecoveryTrace

/-!
# Restriction of a board atlas to one marked copy

The label-count parameter is local to this end. A boundary point can use
an arbitrary locally constant choice of labels on the buffered closed set.
-/

noncomputable section
namespace FiniteDirect.Recovery.Relations
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff unitInterval

variable [FiniteDirect.Regularity] {n m k l : ℕ}
variable {ι J : Type} {B : Board J ι k} {c : ι} {d : FramedCover n m (Edge k)} {D : FramedCover n l (X B)}
    {u : Fin (k+2) → Cell n k}

namespace Match

def selected (h : Match B c d D) (b : Buffer D) (a : IX l) (P : IX m → Prop) :=
  {x : Edge k | inc B c x ∈ b.L a ∧ P (h.pick a x)}

theorem selected_closed (h : Match B c d D) (b : Buffer D) (a : IX l) (P : IX m → Prop) :
    IsClosed (h.selected b a P) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases e : inc B c x ∈ b.L a
  · filter_upwards [h.locally a x (b.inside a e)] with y hy
    exact fun he => hx ⟨e,by rw [← hy]; exact he.2⟩
  have hm : IsClosed {y : Edge k | inc B c y ∈ b.L a} :=
    (b.closed a).preimage (inc B c).continuous
  filter_upwards [hm.isOpen_compl.mem_nhds e] with y hy
  exact fun he => hy he.1

theorem selected_image_closed (h : Match B c d D) (b : Buffer D) (a : IX l)
    (P : IX m → Prop) :
    IsClosed ((fun x : Edge k => x.val.val) '' h.selected b a P) := by
  let _ : CompactSpace (Edge k) := (sphereHomeo k).symm.compactSpace
  exact ((h.selected_closed b a P).isCompact.image (DiskMatch.boundary_cont k)).isClosed

lemma pick_mask (h : Match B c d D) (b : Buffer D) (a : IX l) (j : IX m) :
    ∃ f : Parameters (k+1) → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x : Edge k, inc B c x ∈ b.L a →
        ∀ᶠ y in 𝓝 x.val.val, f y = if h.pick a x = j then 1 else 0 := by
  have h₁ := h.selected_image_closed b a (fun i => i = j)
  have h₂ := h.selected_image_closed b a (fun i => i ≠ j)
  obtain ⟨f,hf,_,yes,no⟩ := smooth_mask h₁ h₂ (by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨z,hz,e⟩
    have en : z = x := DiskMatch.boundary_inj k e
    subst z
    exact hz.2 hx.2)
  refine ⟨f,hf,fun x hx => ?_⟩
  by_cases he : h.pick a x = j
  · simp only [ite_eq_left he]
    exact yes _ ⟨x,⟨hx,he⟩,rfl⟩
  simp only [ite_eq_right he]
  exact no _ ⟨x,⟨hx,he⟩,rfl⟩

/-- The agreement is uniform in the spatial variable, since the cutoffs only
depend on the ambient parameter. -/
theorem view (h : Match B c d D) (b : Buffer D) (t : Trace u d d.U) (a : IX l) :
    ∃ F : View n k, ContDiff ℝ FiniteDirect.order F ∧
      ∀ x : Edge k, inc B c x ∈ b.L a →
        ∀ᶠ y in 𝓝 x.val.val, ∀ z, F (y,z) = t.φ (h.pick a x) (y,z) := by
  choose f hf he using h.pick_mask b a
  refine ⟨fun p => ∑ j, f j p.1 • t.φ j p, ?_, ?_⟩
  · exact ContDiff.sum (fun j _ => (((hf j).of_le (by simp)).comp contDiff_fst).smul (t.smooth j))
  intro x hx
  have e : ∀ᶠ y in 𝓝 x.val.val, ∀ j, f j y = if h.pick a x = j then 1 else 0 :=
    eventually_all.mpr (fun j => he j x hx)
  filter_upwards [e] with y hy z
  simp only [hy, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

lemma shows (h : Match B c d D) {a i : IX l} {x : Edge k}
    (ha : inc B c x ∈ D.U a) (hc : inc B c x ∈ D.U i) {g : Chart (Model n)}
    (hs : Shows (D.pull (inc B c)) a i g x) :
    Shows d (h.pick a x) (h.pick i x) g x := by
  change (∃ t : D.v a (inc B c x) ∈ g.map.source, D.a a i (inc B c x) = germ g (D.v a (inc B c x)) t) at hs
  rw [h.value a x ha,h.arrow a i x ha hc] at hs
  exact hs

/-- Each buffered boundary point keeps the original first integral, its
frame and all transition germs, even where several facets meet. -/
theorem end_trace (t : Trace u d d.U) (h : Match B c d D) (b : Buffer D) :
    Nonempty (Trace u (D.pull (inc B c)) (fun a => {x | inc B c x ∈ b.L a})) := by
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
    change fderiv ℝ (fun z => F a (x.val.val,z)) 0 = (D.M a (inc B c x)).val
    rw [he, t.frame _ x (h.active a x ha), h.frame a x ha]
  intro a i x hx hy g hs
  have ha := b.inside a hx
  have hc := b.inside i hy
  have hd := t.change _ _ x (h.active a x ha) (h.active i x hc) g (h.shows ha hc hs)
  let proj := fun p : Edge k × Model n => p.1.val.val
  have cp : Continuous proj := (DiskMatch.boundary_cont k).comp continuous_fst
  filter_upwards [hd,(cp.tendsto (x,0)).eventually (agree a x hx),
    (cp.tendsto (x,0)).eventually (agree i x hy)] with p hp hp₁ hp₂
  exact ⟨(hp₁ p.2).symm ▸ hp.1,
    (congrArg g.map (hp₁ p.2)).trans (hp.2.trans (hp₂ p.2).symm)⟩

end Match

end FiniteDirect.Recovery.Relations
