import FiniteDirect.RecoverySheetSafe
import FiniteDirect.FrameApprox

/-! A single coefficient tolerance works over the whole boundary and every
closed patch area. The center of an inverse branch is its displayed anchor,
regardless of which labels carry nonzero weights. -/

noncomputable section
namespace FiniteDirect.Recovery

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff

variable [FiniteDirect.Regularity] {n m k : ℕ}
    {u : Fin (k+2) → Cell n k} {d : FramedCover n m (Disk k)} {b : Buffer d}


theorem branch_eventually (D : Registry b) :
    ∀ᶠ e in 𝓝 (0 : Param n m), ∀ i : D.κ, ∀ x ∈ D.area i,
      ((central d x + e).1, d.v (D.p i).anchor x) ∈ (D.p i).F.map.source := by
  apply eventually_all.mpr
  intro i
  let U := {z : Disk k × Param n m |
    ((central d z.1 + z.2).1, d.v (D.p i).anchor z.1) ∈ (D.p i).F.map.source}
  refine compact_tube_zero (D.closed i).isCompact U ?_
  intro x hx
  have hf := D.fits i x hx
  have hv : ContinuousAt (d.v (D.p i).anchor) x :=
    (d.cv _).continuousAt ((d.isOpen _).mem_nhds hf.anchor_in)
  let f := fun z : Disk k × Param n m =>
    ((central d z.1 + z.2).1, d.v (D.p i).anchor z.1)
  have hc : ContinuousAt f (x,0) :=
    (((central_cont d).comp continuous_fst).add continuous_snd).fst.continuousAt.prodMk_nhds
      (hv.comp continuousAt_fst)
  have hh : f (x,0) ∈ (D.p i).F.map.source := by
    unfold f
    simp only [add_zero]
    exact hf.source
  exact hc.preimage_mem_nhds ((D.p i).F.map.open_source.mem_nhds hh)

theorem safe_eventually (t : DiskTrace u d b) (D : Registry b) :
    ∀ᶠ e in 𝓝 (0 : Param n m), ∀ x : Edge k,
      Safe t D x.val (central d x.val + e) := by
  let _ : CompactSpace (Edge k) := (sphereHomeo k).symm.compactSpace
  let f := fun p : Edge k × Param n m => (p.1.val, central d p.1.val + p.2)
  have hc : Continuous f := continuous_fst.subtype_val.prodMk
    (((central_cont d).comp continuous_fst.subtype_val).add continuous_snd)
  have ho := (safe_open t D).preimage hc
  have he : ∀ᶠ e in 𝓝 (0 : Param n m), ∀ x ∈ (univ : Set (Edge k)),
      (x,e) ∈ f ⁻¹' {p : Disk k × Param n m | Safe t D p.1 p.2} := by
    refine compact_tube_zero isCompact_univ _ ?_
    intro x _
    apply ho.mem_nhds
    change Safe t D x.val (central d x.val + 0)
    rw [add_zero]
    exact safe_ideal t D x
  exact he.mono fun _ h x => h x (mem_univ _)


theorem relative_coefficients (t : DiskTrace u d b) (D : Registry b) :
    ∃ A : Parameters (k+1) → Param n m, ContDiff ℝ FiniteDirect.order A ∧
      (∀ x : Disk k, b.Permitted x (A x.val)) ∧
      (∀ x : Disk k, Good D x (A x.val) (vert n m)) ∧ Branch D A ∧
      (∀ x : Edge k, Safe t D x.val (A x.val.val)) := by
  obtain ⟨δ,hδ,hgood⟩ := D.radius
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp
    ((branch_eventually D).and (safe_eventually t D))
  obtain ⟨A,hA,hp,he⟩ := ambient_parameters b (V:=Parameters (k+1))
    (fun x => x.val) continuous_subtype_val Subtype.val_injective (lt_min hδ hη)
  have near (x : Disk k) :
      A x.val - central d x ∈ Metric.ball (0 : Param n m) η := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (lt_min_iff.mp (he x)).2
  refine ⟨A,hA,hp,?_,?_,?_⟩
  · intro x
    exact hgood x _ _ (lt_min_iff.mp (he x)).1 (by
      rw [sub_self (vert n m), norm_zero (E := Inc n m)]
      exact hδ)
  · intro x
    have z := (hball (near x.val)).1 (D.pick x.val) x.val (D.picked x.val)
    rw [add_sub_cancel] at z
    exact z
  · intro x
    have z := (hball (near x.val)).2 x
    rwa [add_sub_cancel] at z

end FiniteDirect.Recovery
