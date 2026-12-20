import FiniteCritical.OverlapBase
import Mathlib.Order.Zorn

/-! # A variable-radius Whitney cover by balls

For an open subset of the unit ball in a nontrivial real normed space, use
a maximal disjoint family of balls of radius one sixteenth of the depth.
Closed triple balls cover, quadruple balls support the partition, and
quintuple balls supply the margin for the moving arguments.
-/

noncomputable section
namespace Critical.GridBuild

open Set Metric Critical.Overlap
open scoped Function

variable {X : Type} [MetricSpace X] {I : Type*} {O : Set X}

/-- The centers chosen from an open set, with disjoint inner balls. -/
structure Covering (I : Type*) (O : Set X) where
  center : I → X
  rad : I → ℝ
  member : ∀ i, center i ∈ O
  positive : ∀ i, 0 < rad i
  depth_eq : ∀ i, depth O (center i) = 16 * rad i
  disjoint : Pairwise (Disjoint on fun i => ball (center i) (rad i))
  covers : ∀ x ∈ O, ∃ i, dist x (center i) ≤ 3 * rad i

/-- Maximality only requires pairwise disjointness. The depth inequality
controls the relative radii as soon as two candidate balls meet. -/
theorem exists_covering (hO : IsOpen O) (hne : Oᶜ.Nonempty) :
    ∃ I : Type, Nonempty (Covering I O) := by
  let r (x : X) := depth O x / 16
  have hr (x : X) (hx : x ∈ O) : 0 < r x := by
    apply div_pos _ (by norm_num : (0 : ℝ) < 16)
    apply (infDist_pos_iff_notMem_closure hne).mp
    rwa [hO.isClosed_compl.closure_eq, notMem_compl_iff]
  let B (x : X) := ball x (r x)
  let T : Set (Set X) := {s | s ⊆ O ∧ s.PairwiseDisjoint B}
  obtain ⟨s, hs⟩ : ∃ s, Maximal (fun s => s ∈ T) s := by
    refine zorn_subset T fun c hc hchain =>
      ⟨⋃₀ c, ⟨sUnion_subset fun a ha => (hc ha).1,
        (pairwiseDisjoint_sUnion hchain.directedOn).mpr fun _ ha => (hc ha).2⟩,
        fun a ha => subset_sUnion_of_mem ha⟩
  refine ⟨s, ⟨⟨Subtype.val, fun i => r i, fun i => hs.prop.1 i.2,
    fun i => hr _ (hs.prop.1 i.2), fun i => ?_, ?_, ?_⟩⟩⟩
  · dsimp [r]
    ring
  · intro i j hij
    exact hs.prop.2 i.property j.property (fun heq => hij (Subtype.ext heq))
  · intro x hx
    by_cases hxs : x ∈ s
    · exact ⟨⟨x,hxs⟩, by simpa only [dist_self] using
        (show (0 : ℝ) ≤ 3 * r x by linarith [hr x hx])⟩
    have hm : ∃ y ∈ s, ¬ Disjoint (B x) (B y) := by
      by_contra! hn
      exact hxs (hs.mem_of_prop_insert ⟨insert_subset hx hs.prop.1,
        hs.prop.2.insert fun y hy _ => hn y hy⟩)
    obtain ⟨y, hy, hxy⟩ := hm
    obtain ⟨z, hz, hz'⟩ := Set.not_disjoint_iff.mp hxy
    have hxz : dist x z < r x := by rw [dist_comm]; exact mem_ball.mp hz
    have hzy : dist z y < r y := mem_ball.mp hz'
    have d : dist x y < r x + r y :=
      (dist_triangle x z y).trans_lt (add_lt_add hxz hzy)
    refine ⟨⟨y,hy⟩, ?_⟩
    change dist x y ≤ 3 * r y
    dsimp [r] at d ⊢
    linarith [depth_step O x y, depth_nonneg O y]

namespace Covering

variable (C : Covering I O)

/-- The support region of a normalized bump. -/
def small (i : I) := closedBall (C.center i) (4 * C.rad i)

/-- The full assignment cell, including the boundary. -/
def big (i : I) := closedBall (C.center i) (5 * C.rad i)

/-- The side parameter used in the derivative and movement estimates. -/
def side (i : I) := 4 * C.rad i

theorem side_pos (i : I) : 0 < C.side i := mul_pos (by norm_num) (C.positive i)

theorem small_subset_big (i : I) : C.small i ⊆ C.big i :=
  closedBall_subset_closedBall (by linarith [C.positive i])

theorem inner_subset_big (i : I) : ball (C.center i) (C.rad i) ⊆ C.big i :=
  ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [C.positive i]))

theorem big_nonempty (i : I) : (C.big i).Nonempty :=
  ⟨C.center i, C.inner_subset_big i (mem_ball_self (C.positive i))⟩

theorem big_subset_ball (i : I) : C.big i ⊆ ball (C.center i) (6 * C.rad i) :=
  closedBall_subset_ball (by linarith [C.positive i])

theorem depth_bounds {i : I} {x : X} (hx : x ∈ C.big i) :
    11 * C.rad i ≤ depth O x ∧ depth O x ≤ 21 * C.rad i := by
  have hdist : dist x (C.center i) ≤ 5 * C.rad i := mem_closedBall.mp hx
  have hlo := depth_step O (C.center i) x
  rw [dist_comm, C.depth_eq] at hlo
  have hhi := depth_step O x (C.center i)
  rw [C.depth_eq] at hhi
  constructor <;> linarith

theorem big_subset (i : I) : C.big i ⊆ O := by
  intro x hx
  by_contra hn
  have h := (C.depth_bounds hx).1
  rw [depth_zero hn] at h
  linarith [C.positive i]

theorem inner_subset (i : I) : ball (C.center i) (C.rad i) ⊆ O :=
  (C.inner_subset_big i).trans (C.big_subset i)

theorem small_subset (i : I) : C.small i ⊆ O :=
  (C.small_subset_big i).trans (C.big_subset i)

theorem depth_small {i : I} {x : X} (hx : x ∈ C.small i) :
    3 * C.side i ≤ depth O x ∧ depth O x ≤ 5 * C.side i := by
  have hd : dist x (C.center i) ≤ 4 * C.rad i := mem_closedBall.mp hx
  have hlo := depth_step O (C.center i) x
  rw [dist_comm, C.depth_eq] at hlo
  have hhi := depth_step O x (C.center i)
  rw [C.depth_eq] at hhi
  unfold side
  constructor <;> linarith

theorem room (i : I) (x y : X) (hx : x ∈ C.small i)
    (hd : dist x y < C.side i / 4) : y ∈ C.big i := by
  have hdist : dist x (C.center i) ≤ 4 * C.rad i := mem_closedBall.mp hx
  apply mem_closedBall.mpr
  unfold side at hd
  linarith [dist_triangle y x (C.center i), dist_comm y x]

/-- Neighboring cells have comparable scales, including at a common boundary. -/
theorem adjacent {i j : I} (h : (C.big i ∩ C.big j).Nonempty) :
    C.rad i ≤ 2 * C.rad j ∧ C.rad j ≤ 2 * C.rad i ∧
    dist (C.center j) (C.center i) ≤ 15 * C.rad i := by
  obtain ⟨x,hxi,hxj⟩ := h
  obtain ⟨hi,hi'⟩ := C.depth_bounds hxi
  obtain ⟨hj,hj'⟩ := C.depth_bounds hxj
  have hdi : dist x (C.center i) ≤ 5 * C.rad i := mem_closedBall.mp hxi
  have hdj : dist x (C.center j) ≤ 5 * C.rad j := mem_closedBall.mp hxj
  refine ⟨by linarith [C.positive j], by linarith [C.positive i], ?_⟩
  linarith [dist_triangle (C.center j) x (C.center i), dist_comm (C.center j) x,
    C.positive i]

end Covering

end Critical.GridBuild
