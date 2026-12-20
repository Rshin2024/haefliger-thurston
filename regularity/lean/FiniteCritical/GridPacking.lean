import FiniteCritical.GridGeometry
import FiniteCritical.CoverFin
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Uniform overlap of Whitney balls

Use a unit net in the fixed closed ball of radius 32. For every cell,
one rescaled copy of the net meets the disjoint inner ball of each
neighbor. Thus the same constant controls all neighbor counts and both
overlap bounds. No measure on the ambient space is needed.
-/

noncomputable section
namespace Critical.GridBuild

open Set Metric Critical.Overlap

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {I : Type*} {O : Set X}

/-- A fixed finite net, independent of the open set and all scale choices. -/
structure Net (X : Type) [NormedAddCommGroup X] where
  nodes : Finset X
  covers : ∀ x ∈ closedBall (0 : X) 32, ∃ y ∈ nodes, dist x y < 1

theorem exists_net (X : Type) [NormedAddCommGroup X] [ProperSpace X] : Nonempty (Net X) := by
  obtain ⟨s, -, hs, hcover⟩ := (isCompact_closedBall (0 : X) 32).finite_cover_balls
    (by norm_num : (0 : ℝ) < 1)
  refine ⟨⟨hs.toFinset, fun x hx => ?_⟩⟩
  obtain ⟨y, hy, he⟩ := mem_iUnion₂.mp (hcover hx)
  exact ⟨y, hs.mem_toFinset.mpr hy, mem_ball.mp he⟩

theorem Net.rescale (N : Net X) (x y : X) (a : ℝ) (ha : 0 < a)
    (hd : dist y x ≤ 32 * a) :
    ∃ z ∈ N.nodes, dist (x + a • z) y < a := by
  let u := a⁻¹ • (y - x)
  have hu : u ∈ closedBall (0 : X) 32 := by
    rw [mem_closedBall, dist_zero_right]
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹),
      ← dist_eq_norm, inv_mul_le_iff₀ ha, mul_comm]
    exact hd
  obtain ⟨z, hz, hdist⟩ := N.covers u hu
  have he : x + a • u = y := by
    dsimp [u]
    rw [smul_inv_smul₀ ha.ne', add_sub_cancel]
  refine ⟨z, hz, ?_⟩
  calc
    dist (x + a • z) y = dist (x + a • z) (x + a • u) := by rw [he]
    _ = a * dist u z := by rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg ha.le, dist_comm]
    _ < a := mul_lt_of_lt_one_right ha hdist

namespace Covering

variable (C : Covering I O)

omit [NormedSpace ℝ X] in
/-- A test point belongs to at most one of the disjoint inner balls. -/
private theorem count_hits (B : Set I) (t : Finset X) (f : X → X)
    (hit : ∀ i ∈ B, ∃ z ∈ t, f z ∈ ball (C.center i) (C.rad i)) :
    ∃ s : Finset I, (∀ i, i ∈ s ↔ i ∈ B) ∧ s.card ≤ t.card := by
  classical
  have h (i : B) : ∃ z : t, f z ∈ ball (C.center i) (C.rad i) := by
    obtain ⟨z,hz,he⟩ := hit i i.property
    exact ⟨⟨z,hz⟩,he⟩
  choose g hg using h
  have hi : Function.Injective g := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have he := hg i
    rw [hij] at he
    exact Set.disjoint_left.mp (C.disjoint hne) he (hg j)
  let _ : Fintype B := Fintype.ofInjective g hi
  refine ⟨Finset.univ.image (fun i : B => (i : I)), ?_, ?_⟩
  · intro i
    constructor
    · intro him
      obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp him
      exact j.property
    · intro hmem
      exact Finset.mem_image.mpr ⟨⟨i,hmem⟩, Finset.mem_univ _, rfl⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← Fintype.card_coe t]
    exact Fintype.card_le_of_injective g hi

omit [NormedSpace ℝ X] in
theorem large_finite [ProperSpace X] (hO : O ⊆ closedBall (0 : X) 1)
    (a : ℝ) (ha : 0 < a) : {i | a ≤ C.side i}.Finite := by
  obtain ⟨t, -, ht, hcover⟩ := (isCompact_closedBall (0 : X) 1).finite_cover_balls
    (by positivity : 0 < a / 4)
  have hh : ∀ i ∈ {i | a ≤ C.side i}, ∃ z ∈ ht.toFinset,
      id z ∈ ball (C.center i) (C.rad i) := by
    intro i hi
    obtain ⟨z, hz, hdist⟩ := mem_iUnion₂.mp (hcover (hO (C.member i)))
    refine ⟨z, ht.mem_toFinset.mpr hz, mem_ball.mpr ?_⟩
    have hd := mem_ball.mp hdist
    change a ≤ 4 * C.rad i at hi
    change dist z (C.center i) < C.rad i
    rw [dist_comm]
    linarith
  obtain ⟨s, hs, -⟩ := C.count_hits _ _ _ hh
  exact s.finite_toSet.subset fun i hi => (hs i).mpr hi

theorem side_le [Nontrivial X] (hO : O ⊆ closedBall (0 : X) 1) (i : I) :
    C.side i ≤ 1 := by
  have h := depth_unit_le hO (C.center i)
  rw [C.depth_eq] at h
  unfold side
  linarith

variable (N : Net X)

private theorem exists_neighbors (i : I) :
    ∃ s : Finset I, (∀ j, j ∈ s ↔ (C.big i ∩ C.big j).Nonempty) ∧
      s.card ≤ N.nodes.card := by
  let a := C.rad i / 2
  have ha : 0 < a := half_pos (C.positive i)
  apply C.count_hits {j | (C.big i ∩ C.big j).Nonempty} N.nodes
    (fun z => C.center i + a • z)
  intro j hj
  obtain ⟨hij, -, hd⟩ := C.adjacent hj
  have hd' : dist (C.center j) (C.center i) ≤ 32 * a := by
    dsimp [a]; linarith [C.positive i]
  obtain ⟨z, hz, hdist⟩ := N.rescale _ _ a ha hd'
  refine ⟨z,hz,mem_ball.mpr ?_⟩
  exact hdist.trans_le (by dsimp [a]; linarith)

/-- Finite neighbor lists, including all cells touching the chosen boundary. -/
def neighbors (i : I) := (C.exists_neighbors N i).choose

theorem mem_neighbors (i j : I) :
    j ∈ C.neighbors N i ↔ (C.big i ∩ C.big j).Nonempty :=
  (C.exists_neighbors N i).choose_spec.1 j

theorem card_neighbors (i : I) : (C.neighbors N i).card ≤ N.nodes.card :=
  (C.exists_neighbors N i).choose_spec.2

private theorem exists_active (x : X) :
    ∃ s : Finset I, (∀ i, i ∈ s ↔ x ∈ C.small i) ∧ s.card ≤ N.nodes.card := by
  classical
  by_cases h : ∃ i, x ∈ C.small i
  · obtain ⟨i,hi⟩ := h
    refine ⟨(C.neighbors N i).filter (fun j => x ∈ C.small j), ?_,
      (Finset.card_filter_le _ _).trans (C.card_neighbors N i)⟩
    intro j
    rw [Finset.mem_filter]
    exact ⟨fun e => e.2, fun hj => ⟨(C.mem_neighbors N i j).mpr
      ⟨x, C.small_subset_big i hi, C.small_subset_big j hj⟩, hj⟩⟩
  · exact ⟨∅, fun i => iff_of_false (Finset.notMem_empty _) (fun hi => h ⟨i,hi⟩), by simp⟩

/-- All support regions meeting the point, including their boundaries. -/
def active (x : X) := (C.exists_active N x).choose

theorem mem_active (x : X) (i : I) : i ∈ C.active N x ↔ x ∈ C.small i :=
  (C.exists_active N x).choose_spec.1 i

theorem card_active (x : X) : (C.active N x).card ≤ N.nodes.card :=
  (C.exists_active N x).choose_spec.2

/-- The full cell overlap in the form consumed by the geometric dual estimate. -/
theorem big_overlap : Critical.Cover.Overlap C.big (N.nodes.card : ℝ) := by
  classical
  intro s x
  simp only [Set.indicator_apply, Finset.sum_boole]
  let A := s.filter fun j => x ∈ C.big j
  have hc : A.card ≤ N.nodes.card := by
    by_cases h : A.Nonempty
    · obtain ⟨i, hi⟩ := h
      have hi' := (Finset.mem_filter.mp hi).2
      have hs : A ⊆ C.neighbors N i := fun j hj =>
        (C.mem_neighbors N i j).mpr ⟨x, hi', (Finset.mem_filter.mp hj).2⟩
      exact (Finset.card_le_card hs).trans (C.card_neighbors N i)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp
  exact_mod_cast hc

end Covering
end Critical.GridBuild
