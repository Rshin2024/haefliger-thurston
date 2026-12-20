import FiniteDirect.RelationsSheetSafe
import FiniteDirect.FrameApprox
import FiniteDirect.RecoverySheetSafe

/-! A single coefficient tolerance works over all marked copies and every
closed patch area. The center of an inverse branch is its displayed anchor,
regardless of which labels carry nonzero weights. -/

noncomputable section
namespace FiniteDirect.Recovery.Relations

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff unitInterval

variable [FiniteDirect.Regularity] {J ι : Type} [Fintype J] [Fintype ι] {n m k : ℕ}
    {B : Board J ι k}
    {u : Family ι n k} {d : FramedCover n m (X B)} {b : Buffer d}

omit [Fintype J] [Fintype ι] in
theorem branch_eventually (D : Registry b) :
    ∀ᶠ e in 𝓝 (0 : Param n m), ∀ i : D.κ, ∀ x ∈ D.area i,
      ((central d x + e).1, d.v (D.p i).anchor x) ∈ (D.p i).F.map.source := by
  apply eventually_all.mpr
  intro i
  let U := {z : X B × Param n m |
    ((central d z.1 + z.2).1, d.v (D.p i).anchor z.1) ∈ (D.p i).F.map.source}
  refine compact_tube_zero (D.closed i).isCompact U ?_
  intro x hx
  have hf := D.fits i x hx
  have hv : ContinuousAt (d.v (D.p i).anchor) x :=
    (d.cv _).continuousAt ((d.isOpen _).mem_nhds hf.anchor_in)
  let f := fun z : X B × Param n m =>
    ((central d z.1 + z.2).1, d.v (D.p i).anchor z.1)
  have hc : ContinuousAt f (x,0) :=
    (((central_cont d).comp continuous_fst).add continuous_snd).fst.continuousAt.prodMk_nhds
      (hv.comp continuousAt_fst)
  have hh : f (x,0) ∈ (D.p i).F.map.source := by
    unfold f
    simp only [add_zero]
    exact hf.source
  exact hc.preimage_mem_nhds ((D.p i).F.map.open_source.mem_nhds hh)

theorem safe_eventually (t : Lift B u d b) (D : Registry b) :
    ∀ᶠ e in 𝓝 (0 : Param n m), ∀ (c : ι) (x : Edge k),
      Safe t D (inc B c x) (central d (inc B c x) + e) := by
  let _ : CompactSpace (Edge k) := (sphereHomeo k).symm.compactSpace
  apply eventually_all.mpr
  intro c
  let f := fun p : Edge k × Param n m => (inc B c p.1, central d (inc B c p.1) + p.2)
  have hc : Continuous f := ((inc B c).continuous.comp continuous_fst).prodMk
    (((central_cont d).comp ((inc B c).continuous.comp continuous_fst)).add continuous_snd)
  have ho := (safe_open t D).preimage hc
  have he : ∀ᶠ e in 𝓝 (0 : Param n m), ∀ x ∈ (univ : Set (Edge k)),
      (x,e) ∈ f ⁻¹' {p : X B × Param n m | Safe t D p.1 p.2} := by
    refine compact_tube_zero isCompact_univ _ ?_
    intro x _
    apply ho.mem_nhds
    change Safe t D (inc B c x) (central d (inc B c x) + 0)
    rw [add_zero]
    exact safe_ideal t D c x
  exact he.mono fun _ h x => h x (mem_univ _)

theorem relative_coefficients (t : Lift B u d b) (D : Registry b) :
    ∃ A : Space J ι k → Param n m, ContDiff ℝ FiniteDirect.order A ∧
      (∀ x : X B, b.Permitted x (A (coord x))) ∧
      (∀ x : X B, Good D x (A (coord x)) (vert n m)) ∧ Branch D A ∧
      (∀ (c : ι) (x : Edge k), Safe t D (inc B c x) (A (coord (inc B c x)))) := by
  obtain ⟨δ,hδ,hgood⟩ := D.radius
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp
    ((branch_eventually D).and (safe_eventually t D))
  obtain ⟨A,hA,hp,he⟩ := ambient_parameters b (V:=Space J ι k)
    coord (coord_cont B) (coord_inj B) (lt_min hδ hη)
  have near (x : X B) :
      A (coord x) - central d x ∈ Metric.ball (0 : Param n m) η := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (lt_min_iff.mp (he x)).2
  refine ⟨A,hA,hp,?_,?_,?_⟩
  · intro x
    exact hgood x _ _ (lt_min_iff.mp (he x)).1 (by
      rw [sub_self (vert n m), norm_zero (E := Inc n m)]
      exact hδ)
  · intro c x
    have z := (hball (near (inc B c x))).1 (D.pick (inc B c x)) (inc B c x) (D.picked (inc B c x))
    rw [add_sub_cancel] at z
    exact z
  · intro c x
    have z := (hball (near (inc B c x))).2 c x
    rwa [add_sub_cancel] at z

end FiniteDirect.Recovery.Relations
