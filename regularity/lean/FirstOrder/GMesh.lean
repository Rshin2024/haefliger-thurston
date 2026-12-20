import FirstOrder.GSmall
import FirstOrder.GAffine
import FiniteDirect.StripMesh
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex

/-! # One mesh for all rows of a finite chain -/
noncomputable section
namespace HTFirst.Time
open Filter FiniteTransport FiniteOrderTools
open AffinePlot (Point Param bary mix mix_apply positive weights)
open scoped Topology

variable {n k m : ℕ} {I : Type}

private lemma bary_ball (v : Strip.V m → Point k) {c : Param k} {δ : ℝ}
    (h : ∀ i, dist (v i).val c < δ) (t : Point m) :
    dist (bary v t).val c < δ := by
  apply Metric.mem_ball.mp
  change mix (fun i => (v i).val) t.val ∈ Metric.ball c δ
  rw [mix_apply]
  exact (convex_ball c δ).sum_mem (fun i _ => positive t i) (weights t)
    (fun i _ => Metric.mem_ball.mpr (h i))

/-- A strict pairwise distance bound on the vertices holds on the whole simplex. -/
theorem bary_dist (v : Strip.V m → Point k) {δ : ℝ}
    (h : ∀ i j, dist (v i).val (v j).val < δ) (a b : Point m) :
    dist (bary v a).val (bary v b).val < δ := by
  apply bary_ball v _ a
  intro i
  rw [dist_comm]
  exact bary_ball v (fun j => h j i) b

private def FineAt (T : Arr n I k) (ε : ℝ) (s : I) (δ : ℝ) : Prop :=
  ∀ v : Strip.V k → Point k, (∀ i j, dist (v i).val (v j).val < δ) →
    Bound (((affine n I).read v T : Arr n I k).val s) ε

/-- Only the finite exceptional set of rows needs a continuity estimate. -/
private lemma fine_rows (T : Arr n I k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s, FineAt T ε s δ := by
  have hf := eventually_cofinite.mp (T.property ε he)
  have hs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ {i | ¬ Bound (T.val i) ε}, FineAt T ε s δ := by
    apply (eventually_all_finite hf).mpr
    intro s _
    obtain ⟨η,hη,small⟩ := small_row (T.val s) ε he
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη)] with δ hδ
    intro v hv a b x
    exact small (bary v a) (bary v b) ((bary_dist v hv a b).trans hδ) x
  filter_upwards [hs] with δ hδ s
  by_cases h : Bound (T.val s) ε
  · exact fun v _ => read_bound v T s h
  · exact hδ s h

/-- A single subdivision depth works for every simplex and every row.
The index type can be infinite, and degree zero is included. -/
theorem divide_bound (z : (obj n I).Ch k) (ε : ℝ) (he : 0 < ε) :
    ∃ l : ℕ, ∀ T ∈ ((affine n I).divide k l z).support, ∀ s, Bound (T.val s) ε := by
  have hs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ T ∈ z.support, ∀ s, FineAt T ε s δ :=
    (eventually_all_finset z.support).mpr fun T _ => fine_rows T ε he
  obtain ⟨δ,hδ,hpos⟩ := (hs.and self_mem_nhdsWithin).exists
  have u : 0 < (k:ℝ) + 1 := by positivity
  obtain ⟨l,hl⟩ := exists_pow_lt_of_lt_one (div_pos (show 0 < δ from hpos) u)
    (by norm_num : (1:ℝ)/2 < 1)
  have hk : (k:ℝ) * (1/2:ℝ)^l < δ :=
    (mul_lt_mul_of_pos_right (lt_add_one (k:ℝ)) (by positivity)).trans
      ((lt_div_iff₀' u).mp hl)
  exact ⟨l, (affine n I).divide_support z (fun T => ∀ s, Bound (T.val s) ε)
    l hk (fun T hT v hv s => hδ T hT s v hv)⟩

end HTFirst.Time
