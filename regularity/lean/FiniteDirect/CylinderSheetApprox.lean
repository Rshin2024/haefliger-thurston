import FiniteDirect.CylinderSheetSafe
import FiniteDirect.FrameApprox
import FiniteDirect.RecoverySheetSafe

/-! A single coefficient tolerance works over both cylinder ends and every
closed patch area. The center of an inverse branch is its displayed anchor,
regardless of which labels carry nonzero weights. -/

noncomputable section
namespace FiniteDirect.Recovery.Cylinder

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff unitInterval

variable [FiniteDirect.Regularity] {n m k : ℕ}
    {u : Family n k} {d : FramedCover n m (X k)} {b : Buffer d}

theorem branch_eventually (D : Registry b) :
    ∀ᶠ e in 𝓝 (0 : Param n m), ∀ i : D.κ, ∀ x ∈ D.area i,
      ((central d x + e).1, d.v (D.p i).anchor x) ∈ (D.p i).F.map.source := by
  let _ : CompactSpace (Edge k) := (sphereHomeo k).symm.compactSpace
  apply eventually_all.mpr
  intro i
  let U := {z : X k × Param n m |
    ((central d z.1 + z.2).1, d.v (D.p i).anchor z.1) ∈ (D.p i).F.map.source}
  refine compact_tube_zero (D.closed i).isCompact U ?_
  intro x hx
  have hf := D.fits i x hx
  have hv : ContinuousAt (d.v (D.p i).anchor) x :=
    (d.cv _).continuousAt ((d.isOpen _).mem_nhds hf.anchor_in)
  let f := fun z : X k × Param n m =>
    ((central d z.1 + z.2).1, d.v (D.p i).anchor z.1)
  have hc : ContinuousAt f (x,0) :=
    (((central_cont d).comp continuous_fst).add continuous_snd).fst.continuousAt.prodMk_nhds
      (hv.comp continuousAt_fst)
  have hh : f (x,0) ∈ (D.p i).F.map.source := by
    unfold f
    simp only [add_zero]
    exact hf.source
  exact hc.preimage_mem_nhds ((D.p i).F.map.open_source.mem_nhds hh)

theorem safe_eventually (t : Lift u d b) (D : Registry b) :
    ∀ᶠ e in 𝓝 (0 : Param n m), ∀ (c : Bool) (x : Edge k),
      Safe t D (inc c x) (central d (inc c x) + e) := by
  let _ : CompactSpace (Edge k) := (sphereHomeo k).symm.compactSpace
  apply eventually_all.mpr
  intro c
  let f := fun p : Edge k × Param n m => (inc c p.1, central d (inc c p.1) + p.2)
  have hc : Continuous f := ((inc c).continuous.comp continuous_fst).prodMk
    (((central_cont d).comp ((inc c).continuous.comp continuous_fst)).add continuous_snd)
  have ho := (safe_open t D).preimage hc
  have he : ∀ᶠ e in 𝓝 (0 : Param n m), ∀ x ∈ (univ : Set (Edge k)),
      (x,e) ∈ f ⁻¹' {p : X k × Param n m | Safe t D p.1 p.2} := by
    refine compact_tube_zero isCompact_univ _ ?_
    intro x _
    apply ho.mem_nhds
    change Safe t D (inc c x) (central d (inc c x) + 0)
    rw [add_zero]
    exact safe_ideal t D c x
  exact he.mono fun _ h x => h x (mem_univ _)

theorem relative_coefficients (t : Lift u d b) (D : Registry b) :
    ∃ A : Space k → Param n m, ContDiff ℝ FiniteDirect.order A ∧
      (∀ x : X k, b.Permitted x (A (coord x))) ∧
      (∀ x : X k, Good D x (A (coord x)) (vert n m)) ∧ Branch D A ∧
      (∀ (c : Bool) (x : Edge k), Safe t D (inc c x) (A (coord (inc c x)))) := by
  let _ : CompactSpace (Edge k) := (sphereHomeo k).symm.compactSpace
  obtain ⟨δ,hδ,hgood⟩ := D.radius
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp
    ((branch_eventually D).and (safe_eventually t D))
  obtain ⟨A,hA,hp,he⟩ := ambient_parameters b (V:=Space k)
    coord (coord_cont k) (coord_inj k) (lt_min hδ hη)
  have near (x : X k) :
      A (coord x) - central d x ∈ Metric.ball (0 : Param n m) η := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (lt_min_iff.mp (he x)).2
  refine ⟨A,hA,hp,?_,?_,?_⟩
  · intro x
    exact hgood x _ _ (lt_min_iff.mp (he x)).1 (by
      rw [sub_self (vert n m), norm_zero (E := Inc n m)]
      exact hδ)
  · intro c x
    have z := (hball (near (inc c x))).1 (D.pick (inc c x)) (inc c x) (D.picked (inc c x))
    rw [add_sub_cancel] at z
    exact z
  · intro c x
    have z := (hball (near (inc c x))).2 c x
    rwa [add_sub_cancel] at z

end FiniteDirect.Recovery.Cylinder
