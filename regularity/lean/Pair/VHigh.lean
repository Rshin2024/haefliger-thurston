import Pair.VMeas
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The difference between the full and retained readings vanishes after
averaging. The row bound on the selected domain gives one integrable
majorant independently of the degree of the polynomial column. -/

noncomputable section
namespace HTPair.V
open HTOrbit.V MeasureTheory Filter
open scoped Topology Classical

variable {G J Y Z : Type} [Group G] [Countable G]
    [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {σ : Measure Z}
    {s : Space G} {K : J → s.X → G → ℝ} {E : J → Set s.X}
    (f : Fiber s ν σ) (h : Rows s K) (b : Trunc s K Set.univ E)

private theorem eval_major [IsFiniteMeasure σ] (y : Y) (D : Set Z)
    (hd : RowBound f h y D) (j : J) (u : G) :
    ∃ B : Z → ℝ, Integrable B σ ∧
      ∀ m z, z ∈ D → ‖eval f h b y m j u z‖ ≤ B z := by
  obtain ⟨C,hC⟩ := hd j u
  refine ⟨fun z => (1 + (f.weight u y z)^2) * |C|, ?_, ?_⟩
  · exact ((integrable_const (1 : ℝ)).add (f.weight_sq u y)).mul_const _
  · intro m z hz
    rw [eval, Real.norm_eq_abs, abs_mul]
    have hw : |f.weight u y z| ≤ 1 + (f.weight u y z)^2 := by
      nlinarith [sq_nonneg (|f.weight u y z| - 1), sq_abs (f.weight u y z)]
    exact mul_le_mul hw
      ((reading_bound f h b y m j u z).trans ((hC z hz).trans (le_abs_self C)))
      (abs_nonneg _) (by positivity)

variable [Countable J] [IsFiniteMeasure σ]

theorem eval_integrable (y : Y) (D : Set Z) (hD : MeasurableSet D)
    (hd : RowBound f h y D) (m : ℕ) (j : J) (u : G) :
    IntegrableOn (eval f h b y m j u) D σ := by
  obtain ⟨B,hB,hb⟩ := eval_major f h b y D hd j u
  exact (hB.integrableOn (s := D)).mono'
    (eval_meas f h b y m j u).aestronglyMeasurable (ae_restrict_of_forall_mem hD (hb m))

theorem high_vanish (y : Y) (D : Set Z) (hD : MeasurableSet D)
    (hd : RowBound f h y D) (hE : ∀ j, MeasurableSet (E j)) (j : J) (u : G) :
    Tendsto (fun m => total f h b y D m j u - lowTotal f h b y D m j u)
      atTop (𝓝 0) := by
  let L (m : ℕ) (z : Z) := f.weight u y z * lowReading f h b y m j u z
  let F (m : ℕ) (z : Z) := eval f h b y m j u z - L m z
  have hL (m : ℕ) : Measurable (L m) :=
    (f.weight_meas u y).mul (lowReading_meas f h b y m j u (hE j))
  obtain ⟨B,hB,hb⟩ := eval_major f h b y D hd j u
  have hF (m : ℕ) : Measurable (F m) := (eval_meas f h b y m j u).sub (hL m)
  have bF (m : ℕ) (z : Z) : ‖F m z‖ ≤ ‖eval f h b y m j u z‖ := by
    by_cases he : s.T u (f.point (y,z)) ∈ E j <;> simp [F, L, lowReading, eval, he]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have bL (m : ℕ) (z : Z) : ‖L m z‖ ≤ ‖eval f h b y m j u z‖ := by
    by_cases he : s.T u (f.point (y,z)) ∈ E j <;> simp [L, lowReading, eval, he]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hi (m : ℕ) : Integrable (L m) (σ.restrict D) :=
    Integrable.mono (eval_integrable f h b y D hD hd m j u)
      (hL m).aestronglyMeasurable (Eventually.of_forall (bL m))
  have hz (z : Z) : Tendsto (fun m => F m z) atTop (𝓝 0) := by
    by_cases he : s.T u (f.point (y,z)) ∈ E j
    · let x := f.point (y,z)
      have ha : s.T (s.rep x u).val x ∈ E j := by
        rw [s.tie_T (s.rep_tie x u)]
        exact he
      have hl : Tendsto (fun m => reading f h b y m j u z) atTop (𝓝 0) :=
        b.annihilate h x (Set.mem_univ _) j (s.rep x u) ha
      simpa only [F, L, lowReading, he, ↓reduceIte, mul_zero, sub_zero, eval] using
        hl.const_mul (f.weight u y z)
    · simpa only [F, L, lowReading, he, ↓reduceIte, eval, sub_self] using
        (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
  have hdct := tendsto_integral_of_dominated_convergence (μ := σ.restrict D)
    (F := F) (f := fun _ => (0 : ℝ)) B
    (fun m => (hF m).aestronglyMeasurable) hB.integrableOn
    (fun m => ae_restrict_of_forall_mem hD fun z hzd => (bF m z).trans (hb m z hzd))
    (Eventually.of_forall hz)
  rw [integral_zero] at hdct
  refine hdct.congr' (Eventually.of_forall fun m => ?_)
  exact integral_sub (eval_integrable f h b y D hD hd m j u) (hi m)

end HTPair.V

