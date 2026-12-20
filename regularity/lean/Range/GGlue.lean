import Range.GData
import Range.GRun
import Range.GRunJets
import Range.LCut
import Mathlib.Analysis.Convex.PathConnected

/-! # Gluing the spatial branches of a motion

The compact set meets each closed ball only in its interior. Smooth
cutoffs therefore retain each branch near its part of the compact set.
A segment in the compact set lies in just one of the disjoint balls.
-/
noncomputable section
namespace HTRange.Geo
open FiniteTransport Critical.Component Metric Filter
open scoped Topology ContDiff

variable {n h m r : ℕ} {K : Set (E n)}
    {F : Field r h K} {P : Pieces m K} {D : Collar F P}

private lemma inside_piece (P : Pieces m K) (i : Fin m) :
    K ∩ closedBall (P.c i) (P.R i) ⊆ ball (P.c i) (P.R i) := by
  rintro x ⟨hx,hi⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (P.cover hx)
  have e : i = j := by
    by_contra hij
    exact Set.disjoint_left.mp (P.sep hij) hi (ball_subset_closedBall hj)
  exact e.symm ▸ hj

private lemma segment_piece (P : Pieces m K) {x y : E n}
    (hxy : segment ℝ x y ⊆ K) :
    ∃ i, segment ℝ x y ⊆ ball (P.c i) (P.R i) := by
  have hx := left_mem_segment ℝ x y
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (P.cover (hxy hx))
  refine ⟨i,(convex_segment x y).isPreconnected.subset_of_closure_inter_subset
    isOpen_ball ⟨x,hx,hi⟩ ?_⟩
  rintro z ⟨hz,hz'⟩
  exact inside_piece P i ⟨hxy hz',closure_ball_subset_closedBall hz⟩

private lemma jets_of_sum (f : Fin m → Δ h → E n → E n)
    (hf : ∀ i, Jets r (f i)) (s : Finset (Fin m)) :
    Jets r (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Jets.const (u := (0 : E n → E n)) contDiff_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

/-- Keep one branch on a spatial neighborhood of each point of K,
simultaneously for all parameters. -/
private lemma Motion.patch (B : Motion D) (hk : IsCompact K) :
    ∃ G : Δ h → E n → E n, Jets r G ∧ ∀ i t x, x ∈ K →
      x ∈ ball (P.c i) (P.R i) → G t =ᶠ[𝓝 x] B.run i t := by
  choose U χ _ hU hχ near off using fun i =>
    HTRange.Local.cutoff (hk.inter_right isClosed_closedBall) isOpen_ball (inside_piece P i)
  let f : Fin m → Δ h → E n → E n := fun i t y => χ i y • B.run i t y
  have hf (i : Fin m) : Jets r (f i) :=
    HTRange.Local.mul_jets (B.run_jets i) (hχ i)
  refine ⟨fun t => ∑ i, f i t,jets_of_sum f hf Finset.univ,?_⟩
  intro i t x hx hi
  filter_upwards [isOpen_ball.mem_nhds hi,near i x ⟨hx,ball_subset_closedBall hi⟩]
    with y hy ey
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · change χ i y • B.run i t y = B.run i t y
    rw [ey,one_smul]
  · intro j _ hji
    have hout : y ∉ U j := fun h =>
      Set.disjoint_left.mp (P.sep hji) (ball_subset_closedBall (hU j h))
        (ball_subset_closedBall hy)
    change χ j y • B.run j t y = 0
    rw [off j y hout,zero_smul]

/-- A separated motion gives a straight chart on K extending all
prescribed boundary values. The case of an empty K is included. -/
theorem Motion.finish (B : Motion D) (hr : 1 ≤ r) (hk : IsCompact K) :
    ∃ H : ChartOn r (Δ h) K, Straight H ∧
      ∀ t ∈ rim h, Set.EqOn (H.f t) (F.f t) K := by
  obtain ⟨G,hG,he⟩ := B.patch hk
  have inj (t : Δ h) : Set.InjOn (G t) K := by
    intro x hx y hy hxy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (P.cover hx)
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (P.cover hy)
    exact B.run_inj hr t i j x y (ball_subset_closedBall hi) (ball_subset_closedBall hj)
      ((he i t x hx hi).eq_of_nhds.symm.trans (hxy.trans (he j t y hy hj).eq_of_nhds))
  have scalar (t : Δ h) (x : E n) (hx : x ∈ K) :
      ∃ a : ℝ, 0 < a ∧ fderiv ℝ (G t) x = a • ContinuousLinearMap.id ℝ (E n) := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (P.cover hx)
    rw [(he i t x hx hi).fderiv_eq]
    exact B.run_scalar hr i t x hx
  have reg (t : Δ h) (x : E n) (hx : x ∈ K) : IsUnit (fderiv ℝ (G t) x) := by
    obtain ⟨a,ha,ea⟩ := scalar t x hx
    rw [ea]
    refine ⟨⟨_,a⁻¹ • ContinuousLinearMap.id ℝ (E n),?_,?_⟩,rfl⟩
    · exact ContinuousLinearMap.ext fun v => smul_inv_smul₀ ha.ne' v
    · exact ContinuousLinearMap.ext fun v => inv_smul_smul₀ ha.ne' v
  refine ⟨⟨G,hG,inj,reg⟩,⟨scalar,?_⟩,?_⟩
  · intro t x y hxy
    obtain ⟨i,hi⟩ := segment_piece P hxy
    have ex := he i t x (hxy (left_mem_segment ℝ x y)) (hi (left_mem_segment ℝ x y))
    have ey := he i t y (hxy (right_mem_segment ℝ x y)) (hi (right_mem_segment ℝ x y))
    change fderiv ℝ (G t) y = fderiv ℝ (G t) x
    rw [ey.fderiv_eq,ex.fderiv_eq]
    exact B.run_flat hr i t x y hxy
  · intro t ht x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (P.cover hx)
    exact (he i t x hx hi).eq_of_nhds.trans (B.run_rim i t ht x)

end HTRange.Geo
