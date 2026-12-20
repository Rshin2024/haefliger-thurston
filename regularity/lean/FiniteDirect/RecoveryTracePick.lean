import FiniteDirect.Recovery
import FiniteDirect.RecoveryTraceMask

/-! # Ambient masks for a locally constant choice of boundary labels

A single smooth formula agrees with each selected chart on a whole
parameter neighborhood of every boundary point where that chart is active.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteDirect.Recovery
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff

variable {n m k l : ℕ} {d : FramedCover n m (Edge k)} {D : FramedCover n l (Disk k)}
    {u : Fin (k+2) → Cell n k}

namespace DiskMatch

omit [FiniteDirect.Regularity] in
lemma boundary_cont (k : ℕ) :
    Continuous (fun x : Edge k => x.val.val) :=
  continuous_subtype_val.comp continuous_subtype_val

omit [FiniteDirect.Regularity] in
lemma boundary_inj (k : ℕ) :
    Function.Injective (fun x : Edge k => x.val.val) :=
  fun _ _ e => Subtype.ext (Subtype.ext e)

def selected (h : DiskMatch d D) (b : Buffer D) (a : IX l) (P : IX m → Prop) :=
  {x : Edge k | x.val ∈ b.L a ∧ P (h.pick a x)}

lemma selected_closed (h : DiskMatch d D) (b : Buffer D) (a : IX l) (P : IX m → Prop) :
    IsClosed (h.selected b a P) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases e : x.val ∈ b.L a
  · filter_upwards [h.locally a x (b.inside a e)] with y hy
    exact fun he => hx ⟨e,by rw [← hy]; exact he.2⟩
  have hm : IsClosed {y : Edge k | y.val ∈ b.L a} :=
    (b.closed a).preimage continuous_subtype_val
  filter_upwards [hm.isOpen_compl.mem_nhds e] with y hy
  exact fun he => hy he.1

lemma selected_image_closed (h : DiskMatch d D) (b : Buffer D)
    (a : IX l) (P : IX m → Prop) :
    IsClosed ((fun x : Edge k => x.val.val) '' h.selected b a P) := by
  have : CompactSpace (Edge k) := by
    apply isCompact_univ_iff.mp
    rw [← Set.range_eq_univ.mpr (cover_quotient k).surjective]
    exact isCompact_range (cover k).continuous
  exact ((h.selected_closed b a P).isCompact.image (boundary_cont k)).isClosed

lemma pick_mask (h : DiskMatch d D) (b : Buffer D) (a : IX l) (j : IX m) :
    ∃ f : Parameters (k+1) → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x : Edge k, x.val ∈ b.L a →
        ∀ᶠ y in 𝓝 x.val.val, f y = if h.pick a x = j then 1 else 0 := by
  have h₁ := h.selected_image_closed b a (fun i => i = j)
  have h₂ := h.selected_image_closed b a (fun i => i ≠ j)
  obtain ⟨f,hf,_,yes,no⟩ := smooth_mask h₁ h₂ (by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨z,hz,e⟩
    have en : z = x := boundary_inj k e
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
theorem view (h : DiskMatch d D) (b : Buffer D) (t : Trace u d d.U) (a : IX l) :
    ∃ F : View n k, ContDiff ℝ FiniteDirect.order F ∧
      ∀ x : Edge k, x.val ∈ b.L a →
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

end DiskMatch

end FiniteDirect.Recovery
