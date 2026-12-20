import Orbit.WGridInterface
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform estimates for the sum of the disjoint nonnegative cell profiles. -/
noncomputable section
namespace HTOrbit.GridData
open Metric

variable {d : Shape} {n : ℕ} {G : Grid d n} {x : E d} {r β a L : ℝ}
    (h : GridData x r β a L G)

include h

/-- Even at a boundary point of a support, all the other terms vanish. -/
theorem total_eq_of_mem (i : Cell d n) (y : E d) (hy : y ∈ tsupport (G.bump i)) :
    G.total y = G.bump i y := by
  unfold Grid.total
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_
  intro j _ hji
  by_contra hn
  exact Set.disjoint_left.mp (h.sep hji) (subset_tsupport _ hn) hy

theorem total_inner (i : Cell d n) (y : E d)
    (hy : dist y (G.center i) < β * (wh n ^ 8)⁻¹) : G.total y = 1 := by
  have he := h.inner i y hy
  exact (h.total_eq_of_mem i y (subset_tsupport _ (he.trans_ne one_ne_zero))).trans he

theorem total_out (y : E d) (hy : y ∉ closedBall x r) : G.total y = 0 := by
  refine Finset.sum_eq_zero ?_
  intro i _
  by_contra hn
  exact hy (h.loc i (subset_tsupport _ hn))

theorem total_loc : tsupport G.total ⊆ closedBall x r := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  by_contra hnot
  exact hy (h.total_out y hnot)

theorem total_cont : Continuous G.total := by
  unfold Grid.total
  exact continuous_finsetSum _ fun i _ => (h.reg i).continuous

theorem total_nonneg (y : E d) : 0 ≤ G.total y :=
  Finset.sum_nonneg fun j _ => h.nonneg j y

theorem bump_le_total (i : Cell d n) (y : E d) : G.bump i y ≤ G.total y :=
  Finset.single_le_sum (fun j _ => h.nonneg j y) (Finset.mem_univ i)

theorem total_is_bump (y : E d) : ∃ i, G.total y = G.bump i y := by
  by_cases hact : ∃ i, G.bump i y ≠ 0
  · obtain ⟨i,hi⟩ := hact
    exact ⟨i, h.total_eq_of_mem i y (subset_tsupport _ hi)⟩
  · push Not at hact
    let i : Cell d n := fun _ => 0
    exact ⟨i, (Finset.sum_eq_zero (s := Finset.univ)
      (f := fun j => G.bump j y) (fun j _ => hact j)).trans (hact i).symm⟩

theorem total_abs_le (y : E d) : |G.total y| ≤ 1 := by
  obtain ⟨i,hi⟩ := h.total_is_bump y
  rw [hi]
  exact h.le i y

theorem total_le (y : E d) : G.total y ≤ 1 :=
  (le_abs_self _).trans (h.total_abs_le y)

theorem bump_lip (i : Cell d n) (y z : E d) :
    |G.bump i y - G.bump i z| ≤ L * wh n ^ 8 * dist y z := by
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (Set.univ : Set (E d))).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := G.bump i) (fun y _ => (h.reg i).differentiable one_ne_zero y)
    (fun y _ => h.deriv i y) (Set.mem_univ z) (Set.mem_univ y)

/-- Since the total is the maximum, no factor counting cells is needed. -/
theorem total_lip (y z : E d) :
    |G.total y - G.total z| ≤ L * wh n ^ 8 * dist y z := by
  have bound (u v : E d) : G.total u - G.total v ≤ L * wh n ^ 8 * dist u v := by
    obtain ⟨i,hi⟩ := h.total_is_bump u
    rw [hi]
    exact (sub_le_sub_left (h.bump_le_total i v) _).trans
      ((le_abs_self _).trans (h.bump_lip i u v))
  exact abs_sub_le_iff.mpr ⟨bound y z, by rw [dist_comm]; exact bound z y⟩

end HTOrbit.GridData
