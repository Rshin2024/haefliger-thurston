import Range.BSplit
import Range.MX

/-! Restriction to a relatively clopen part of a compact carrier. -/
noncomputable section
namespace HTRange
open FiniteTransport Critical.Component Critical.Shift Equiv Filter
open scoped Topology

variable {n r k : ℕ} {U W : Set (E n)}

namespace XObj

/-- A based simplex preserves each relatively clopen part at every parameter. -/
theorem mem_split (x : XObj n r U k) (h : Split U W) (s : Δ k) (a : E n) :
    x.val.val s a ∈ W ↔ a ∈ W := by
  obtain ⟨L, _, hL, hs⟩ := x.property
  by_cases ha : a ∈ U
  · let f : Δ k → U := fun t => ⟨x.val.val t a, ((hs t).mono hL).maps ha⟩
    have hf : Continuous f := Continuous.subtype_mk
      (x.val.regular.jets.value.comp (continuous_id.prodMk continuous_const)) _
    have ht : IsClopen {t : Δ k | x.val.val t a ∈ W} := h.clopen.preimage hf
    have he : x.val.val (origin k) a = a := by rw [x.val.start]; rfl
    constructor
    · intro H
      have H' : origin k ∈ {t : Δ k | x.val.val t a ∈ W} := by
        rw [ht.eq_univ ⟨s,H⟩]
        exact Set.mem_univ _
      exact he ▸ (show x.val.val (origin k) a ∈ W from H')
    · intro H
      have H' : x.val.val (origin k) a ∈ W := he.symm ▸ H
      change s ∈ {t : Δ k | x.val.val t a ∈ W}
      rw [ht.eq_univ ⟨origin k,H'⟩]
      exact Set.mem_univ _
  · rw [((hs s).mono hL) a ha]

theorem inv_mem_split (x : XObj n r U k) (h : Split U W) (s : Δ k) (a : E n) :
    (x.val.val s)⁻¹ a ∈ W ↔ a ∈ W := by
  have he : x.val.val s ((x.val.val s)⁻¹ a) = a := (x.val.val s).apply_symm_apply a
  simpa only [he] using
    (x.mem_split h s ((x.val.val s)⁻¹ a)).symm

private theorem compact_piece {L : Set (E n)} (hc : IsCompact L) (hs : L ⊆ U)
    (hw : IsClosed (Subtype.val ⁻¹' W : Set U)) : IsCompact (L ∩ W) := by
  obtain ⟨V,hV,he⟩ := isClosed_induced_iff.mp hw
  have eq : L ∩ V = L ∩ W := by
    ext a
    refine and_congr_right fun ha => ?_
    exact Set.ext_iff.mp he ⟨a,hs ha⟩
  rw [← eq]
  exact hc.inter_right hV

open scoped Classical in
private def patch (W : Set (E n)) (f : E n → E n) (a : E n) : E n :=
  if a ∈ W then f a else a

private theorem patch_in {a : E n} (f : E n → E n) (ha : a ∈ W) :
    patch W f a = f a := by simp [patch,ha]

private theorem patch_out {a : E n} (f : E n → E n) (ha : a ∉ W) :
    patch W f a = a := by simp [patch,ha]

private def patchPerm (x : XObj n r U k) (h : Split U W) (s : Δ k) : Perm (E n) where
  toFun := patch W (x.val.val s)
  invFun := patch W ((x.val.val s)⁻¹ : Perm (E n))
  left_inv a := by
    by_cases ha : a ∈ W
    · rw [patch_in _ ha, patch_in _ ((x.mem_split h s a).mpr ha)]
      exact (x.val.val s).symm_apply_apply a
    · rw [patch_out _ ha, patch_out _ ha]
  right_inv a := by
    by_cases ha : a ∈ W
    · rw [patch_in _ ha, patch_in _ ((x.inv_mem_split h s a).mpr ha)]
      exact (x.val.val s).apply_symm_apply a
    · rw [patch_out _ ha, patch_out _ ha]

private theorem patch_jets {p : Δ k → Perm (E n)} {L : Set (E n)}
    (h : Split U W) (hc : IsCompact L) (hl : L ⊆ U)
    (hs : ∀ t, Supported L (p t)) (hp : Family r p) :
    Jets r (fun t => patch W (p t)) := by
  have left := compact_piece hc hl h.clopen.isClosed
  have right : IsCompact (L ∩ Wᶜ) := compact_piece hc hl h.clopen.compl.isClosed
  have localize (a : E n) :
      ∃ q : Δ k → E n → E n, Jets r q ∧ ∀ᶠ b in 𝓝 a, ∀ t, patch W (p t) b = q t b := by
    by_cases ha : a ∈ W
    · refine ⟨fun t => p t, hp.jets,
        (right.isClosed.isOpen_compl.eventually_mem (show a ∉ L ∩ Wᶜ from fun e => e.2 ha)).mono ?_⟩
      intro b hb t
      by_cases hbw : b ∈ W
      · exact patch_in _ hbw
      · exact (patch_out (p t) hbw).trans (hs t b (fun e => hb ⟨e,hbw⟩)).symm
    · refine ⟨fun _ => id, Jets.const contDiff_id,
        (left.isClosed.isOpen_compl.eventually_mem (show a ∉ L ∩ W from fun e => ha e.2)).mono ?_⟩
      intro b hb t
      by_cases hbw : b ∈ W
      · rw [patch_in _ hbw, hs t b (fun e => hb ⟨e,hbw⟩)]; rfl
      · exact patch_out _ hbw
  constructor
  · intro t
    apply contDiff_iff_contDiffAt.mpr
    intro a
    obtain ⟨q,hq,he⟩ := localize a
    exact (hq.regular t).contDiffAt.congr_of_eventuallyEq (he.mono fun _ hb => hb t)
  · intro j hj
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨q,hq,he⟩ := localize y.2
    apply (hq.joint j hj).continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt he.eventually_nhds] with z hz
    have heq : patch W (p z.1) =ᶠ[𝓝 z.2] q z.1 := hz.mono fun _ hb => hb z.1
    exact (heq.iteratedFDeriv ℝ j).eq_of_nhds

private theorem patch_regular (x : XObj n r U k) (h : Split U W) :
    Family r (patchPerm x h) := by
  obtain ⟨L, hc, hl, hs⟩ := x.property
  obtain ⟨R,hR⟩ := x.val.regular.support
  refine ⟨⟨R, ?_⟩, patch_jets h hc hl hs x.val.regular, ?_⟩
  · intro t a ha
    change patch W (x.val.val t) a = a
    by_cases hw : a ∈ W
    · rw [patch_in _ hw, hR t a ha]
    exact patch_out _ hw
  · intro t
    exact (patch_jets (p := fun s => (x.val.val s)⁻¹) h hc hl
      (fun s => (hs s).inv) x.val.regular.inv).regular t

/-- On the selected clopen part keep the plot, and fix its complement. -/
def restrict (x : XObj n r U k) (h : Split U W) : XObj n r W k := by
  refine ⟨⟨patchPerm x h, patch_regular x h, ?_⟩, ?_⟩
  · apply Perm.ext
    intro a
    change patch W (x.val.val (origin k)) a = a
    rw [x.val.start]
    by_cases ha : a ∈ W
    · exact patch_in _ ha
    exact patch_out _ ha
  · obtain ⟨L,hc,hl,hs⟩ := x.property
    refine ⟨L ∩ W, compact_piece hc hl h.clopen.isClosed, Set.inter_subset_right, ?_⟩
    intro t a ha
    change patch W (x.val.val t) a = a
    by_cases hw : a ∈ W
    · rw [patch_in _ hw, hs t a (fun e => ha ⟨e,hw⟩)]
    exact patch_out _ hw

theorem restrict_in (x : XObj n r U k) (h : Split U W) (s : Δ k)
    {a : E n} (ha : a ∈ W) : (x.restrict h).val.val s a = x.val.val s a :=
  patch_in _ ha

theorem restrict_out (x : XObj n r U k) (h : Split U W) (s : Δ k)
    {a : E n} (ha : a ∉ W) : (x.restrict h).val.val s a = a :=
  patch_out _ ha

theorem restrict_inv_in (x : XObj n r U k) (h : Split U W) (s : Δ k)
    {a : E n} (ha : a ∈ W) : ((x.restrict h).val.val s)⁻¹ a = (x.val.val s)⁻¹ a :=
  patch_in _ ha

theorem restrict_inv_out (x : XObj n r U k) (h : Split U W) (s : Δ k)
    {a : E n} (ha : a ∉ W) : ((x.restrict h).val.val s)⁻¹ a = a :=
  patch_out _ ha

/-- The inverse of the new base value preserves the same clopen part. -/
theorem restrict_pull (x : XObj n r U k) (h : Split U W) {j : ℕ}
    (u : Fin (j+1) → Fin (k+1)) : (x.pull u).restrict h = (x.restrict h).pull u := by
  apply XObj.ext
  intro s
  apply Perm.ext
  intro a
  let t : Δ k := stdSimplex.map u s
  let o : Δ k := stdSimplex.map u (origin j)
  by_cases ha : a ∈ W
  · rw [(x.pull u).restrict_in h s ha]
    change x.val.val t ((x.val.val o)⁻¹ a) =
      (x.restrict h).val.val t (((x.restrict h).val.val o)⁻¹ a)
    rw [x.restrict_inv_in h o ha, x.restrict_in h t ((x.inv_mem_split h o a).mpr ha)]
  · rw [(x.pull u).restrict_out h s ha]
    change a = (x.restrict h).val.val t (((x.restrict h).val.val o)⁻¹ a)
    rw [x.restrict_inv_out h o ha, x.restrict_out h t ha]

end XObj
end HTRange
