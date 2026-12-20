import Pair.VRead
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Measurability and pointwise bounds for scalar fiber readings -/

noncomputable section
namespace HTPair.V
open HTOrbit.V MeasureTheory
open scoped Classical

variable {G J Y Z : Type} [Group G] [Countable G]
    [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {σ : Measure Z}
    {s : Space G} {K : J → s.X → G → ℝ} {E : J → Set s.X}
    (f : Fiber s ν σ) (h : Rows s K) (b : Trunc s K Set.univ E)

omit [Countable G] in
private theorem fiber_point_meas (y : Y) :
    Measurable (fun z : Z => f.point (y,z)) :=
  f.point_meas.comp (measurable_const.prodMk measurable_id)

theorem rowNorm_meas (y : Y) (j : J) (u : G) :
    Measurable (rowNorm f h y j u) := by
  have hs := s.meas_tsum_real (fun x a => (h.row j x (s.rep x u) a)^2)
    (fun a => (h.kernel_meas j u a).pow_const 2)
  have hn : Measurable (fun x => ‖h.row j x (s.rep x u)‖) := by
    simpa only [sq_tsum, Real.sqrt_sq (norm_nonneg _)] using hs.sqrt
  exact hn.comp (fiber_point_meas f y)

theorem reading_bound (y : Y) (m : ℕ) (j : J) (u : G) (z : Z) :
    |reading f h b y m j u z| ≤ |rowNorm f h y j u z| := by
  let x := f.point (y,z)
  exact (abs_real_inner_le_norm (h.row j x (s.rep x u)) (b.vec m x)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (b.vec_norm m x)).trans (le_abs_self _))

theorem diag_nonneg (y : Y) (m : ℕ) (z : Z) : 0 ≤ diag f b y m z := by
  let x := f.point (y,z)
  change 0 ≤ b.vec m x (s.o x)
  rw [← inner_δ]
  exact iterate_nonneg (b.U_norm m x) _ _

theorem diag_le_one (y : Y) (m : ℕ) (z : Z) : diag f b y m z ≤ 1 := by
  let x := f.point (y,z)
  change b.vec m x (s.o x) ≤ 1
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact (lp.norm_apply_le_norm (by norm_num) (b.vec m x) (s.o x)).trans (b.vec_norm m x)

variable [Countable J]

theorem reading_meas (y : Y) (m : ℕ) (j : J) (u : G) :
    Measurable (reading f h b y m j u) := by
  have hi : Measurable (fun x => inner ℝ (h.row j x (s.rep x u)) (b.vec m x)) := by
    simp only [inner_tsum]
    exact s.meas_tsum_real
      (fun x a => h.row j x (s.rep x u) a * b.vec m x a)
      (fun a => (h.kernel_meas j u a).mul ((b.P_square m).meas a 1))
  exact hi.comp (fiber_point_meas f y)

theorem diag_meas (y : Y) (m : ℕ) : Measurable (diag f b y m) :=
  ((b.P_square m).meas 1 1).comp (fiber_point_meas f y)

theorem eval_meas (y : Y) (m : ℕ) (j : J) (u : G) :
    Measurable (eval f h b y m j u) :=
  (f.weight_meas u y).mul (reading_meas f h b y m j u)

theorem lowReading_meas (y : Y) (m : ℕ) (j : J) (u : G) (hE : MeasurableSet (E j)) :
    Measurable (lowReading f h b y m j u) := by
  have he : MeasurableSet {z : Z | s.T u (f.point (y,z)) ∈ E j} :=
    ((s.preserve u).measurable.comp (fiber_point_meas f y)) hE
  exact Measurable.ite he measurable_const (reading_meas f h b y m j u)

end HTPair.V
