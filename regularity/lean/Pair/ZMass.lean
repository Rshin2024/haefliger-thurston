import Pair.WGridInterface
import Pair.CEntry
import Mathlib.MeasureTheory.Measure.Real

/-! Pulling the grid back along an actor preserves disjointness of its closed
supports. Their total volume is bounded by one ball at every scale. -/
noncomputable section
namespace HTPair
open Metric MeasureTheory
open scoped ContDiff

variable {d : Shape} {n : ℕ} {x : E d} {C r β a L : ℝ} {G : Grid d n} {g : D d}

theorem grid_comp_support (hg : ctrl C g) (hG : GridData x r β a L G)
    (j : Cell d n) :
    tsupport (fun y => G.bump j (g y)) ⊆ closedBall 0 (max C (r + ‖x‖)) := by
  intro y hy
  by_cases hc : y ∈ closedBall (0 : E d) C
  · exact closedBall_subset_closedBall (le_max_left _ _) hc
  have hp : g y ∈ tsupport (G.bump j) :=
    tsupport_comp_subset_preimage (G.bump j) hg.1.regular.continuous hy
  rw [hg.1.supp y hc] at hp
  have h := mem_closedBall.mp (hG.loc j hp)
  rw [dist_eq_norm] at h
  exact mem_closedBall_zero_iff.mpr ((norm_le_norm_sub_add y x).trans
    ((add_le_add h (le_refl ‖x‖)).trans (le_max_right _ _)))

theorem grid_comp_compact (hg : ctrl C g) (hG : GridData x r β a L G)
    (j : Cell d n) : HasCompactSupport (fun y => G.bump j (g y)) :=
  (isCompact_closedBall (0 : E d) (max C (r + ‖x‖))).of_isClosed_subset
    (isClosed_tsupport _) (grid_comp_support hg hG j)

theorem grid_comp_volume (hg : ctrl C g) (hG : GridData x r β a L G) :
    ∑ j, (volume (tsupport (fun y => G.bump j (g y)))).toReal ≤
      volume.real (closedBall (0 : E d) (max C (r + ‖x‖))) := by
  let S : Cell d n → Set (E d) := fun j => tsupport (fun y => G.bump j (g y))
  have hp (j : Cell d n) : S j ⊆ (g : E d → E d) ⁻¹' tsupport (G.bump j) :=
    tsupport_comp_subset_preimage (G.bump j) hg.1.regular.continuous
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp (hG.sep hij) (hp i hi) (hp j hj)
  have hm (j : Cell d n) : MeasurableSet (S j) :=
    (isClosed_tsupport _).measurableSet
  have hf (j : Cell d n) : volume (S j) ≠ ⊤ :=
    (grid_comp_compact hg hG j).isCompact.measure_lt_top.ne
  change (∑ j, volume.real (S j)) ≤ _
  rw [← measureReal_iUnion_fintype (μ := volume) (f := S) hd hm hf]
  exact measureReal_mono (Set.iUnion_subset fun j => grid_comp_support hg hG j)
    (isCompact_closedBall _ _).measure_lt_top.ne

theorem grid_comp_fderiv (hg : ctrl C g) (hG : GridData x r β a L G)
    (j : Cell d n) (y : E d) :
    ‖fderiv ℝ (fun z => G.bump j (g z)) y‖ ≤ (L * (C+1)) * wh n ^ 8 := by
  change ‖fderiv ℝ (G.bump j ∘ (g : E d → E d)) y‖ ≤ _
  rw [fderiv_comp y ((hG.reg j).differentiable_one (g y))
    (hg.1.regular.differentiable (by simp) y)]
  calc
    _ ≤ ‖fderiv ℝ (G.bump j) (g y)‖ * ‖fderiv ℝ (g : E d → E d) y‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (L * wh n ^ 8) * (C+1) :=
      mul_le_mul (hG.deriv j (g y)) (hg.fderiv_bound y) (norm_nonneg _)
        ((norm_nonneg _).trans (hG.deriv j (g y)))
    _ = _ := mul_right_comm _ _ _

/-- One constant for all pulled-back cells, also bounding the sum of their
support volumes. The scale indices may be an arbitrary subsequence. -/
theorem grid_comp_mass {N : ℕ → ℕ} {G : ∀ n, Grid d (N n)} {b : Maps d}
    (hb : uniformD b) (hL : 1 ≤ L) (hG : ∀ n, GridData x r β a L (G n)) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ n j, ContDiff ℝ 1 (fun y => (G n).bump j (b n y))) ∧
      (∀ n j, HasCompactSupport (fun y => (G n).bump j (b n y))) ∧
      (∀ n j y, |(G n).bump j (b n y)| ≤ C) ∧
      (∀ n j y, ‖fderiv ℝ (fun z => (G n).bump j (b n z)) y‖ ≤ C * wh (N n) ^ 8) ∧
      (∀ n, ∑ j, (volume (tsupport (fun y => (G n).bump j (b n y)))).toReal ≤ C) := by
  obtain ⟨M, hM, hg⟩ := hb
  let C := max (L * (M+1)) (volume.real (closedBall (0 : E d) (max M (r + ‖x‖))))
  have hc : L * (M+1) ≤ C := le_max_left _ _
  have h1 : 1 ≤ C :=
    (one_le_mul_of_one_le_of_one_le hL (le_add_of_nonneg_left (zero_le_one.trans hM))).trans hc
  refine ⟨C, h1, ?_, fun n j => grid_comp_compact (hg n) (hG n) j,
    fun n j y => ((hG n).le j (b n y)).trans h1, ?_, ?_⟩
  · intro n j
    exact ((hG n).reg j).comp ((hg n).1.regular.of_le (by simp))
  · intro n j y
    exact (grid_comp_fderiv (hg n) (hG n) j y).trans
      (mul_le_mul_of_nonneg_right hc (by positivity))
  · intro n
    exact (grid_comp_volume (hg n) (hG n)).trans (le_max_right _ _)

end HTPair
