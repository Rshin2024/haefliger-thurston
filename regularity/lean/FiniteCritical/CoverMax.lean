import FiniteCritical.CoverFin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity

/-! The uncentered weak (1,1) bound in a finite-dimensional real normed space.
The open superlevel set is expressed by witnessing balls. This includes infinite
maximal density, without needing a convention for infinite suprema in ℝ.
-/

namespace Critical.Cover
open MeasureTheory Set Metric
open scoped ENNReal

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure]

theorem ball_scale (x y : E) {k : ℝ} (hk : 0 < k) (r : ℝ) :
    ν.real (ball y (k * r)) = k ^ Module.finrank ℝ E * ν.real (ball x r) := by
  rw [Measure.addHaar_real_ball_center ν x r, measureReal_def,
    Measure.addHaar_ball_mul_of_pos ν y hk, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hk.le _)]
  rfl

omit [BorelSpace E] in
theorem ball_real_pos (x : E) {r : ℝ} (hr : 0 < r) : 0 < ν.real (ball x r) :=
  ENNReal.toReal_pos (measure_ball_pos ν x hr).ne' measure_ball_lt_top.ne

omit [BorelSpace E] in
theorem union_balls_finite (s : Finset I) (c : I → E) (r : I → ℝ) :
    ν (⋃ i ∈ s, ball (c i) (r i)) ≠ ∞ := by
  apply ne_of_lt
  exact lt_of_le_of_lt (measure_biUnion_finset_le _ _)
    (ENNReal.sum_lt_top.mpr (fun _ _ => measure_ball_lt_top))

/-- A finite version valid for arbitrary mass functions satisfying disjoint packing. -/
theorem finite_weak (s : Finset I) (c : I → E) (r : I → ℝ)
    (m : Set E → ℝ) {T M : ℝ} (hT : 0 ≤ T)
    (hr : ∀ i ∈ s, 0 < r i)
    (hhot : ∀ i ∈ s, T * ν.real (ball (c i) (r i)) ≤ m (ball (c i) (r i)))
    (hpack : ∀ d : Finset I, d ⊆ s →
      (d : Set I).PairwiseDisjoint (fun i => ball (c i) (r i)) →
      ∑ i ∈ d, m (ball (c i) (r i)) ≤ M)
    {A : Set E} (hA : A ⊆ ⋃ i ∈ s, ball (c i) (r i)) :
    T * ν.real A ≤ 3 ^ Module.finrank ℝ E * M := by
  obtain ⟨d,hd,hdis,hcover⟩ := extract s c r hr
  have hsub : A ⊆ ⋃ j ∈ d, ball (c j) (3 * r j) := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp (hA hx)
    obtain ⟨j,hj,he⟩ := hcover i hi
    exact Set.mem_iUnion₂.mpr ⟨j,hj,he hxi⟩
  calc
    T * ν.real A ≤ T * ν.real (⋃ j ∈ d, ball (c j) (3 * r j)) :=
      mul_le_mul_of_nonneg_left (measureReal_mono hsub
        (union_balls_finite ν d c (fun j => 3 * r j))) hT
    _ ≤ T * ∑ j ∈ d, ν.real (ball (c j) (3 * r j)) :=
      mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _) hT
    _ = 3 ^ Module.finrank ℝ E * ∑ j ∈ d, T * ν.real (ball (c j) (r j)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ball_scale ν (c j) (c j) (by norm_num : (0:ℝ) < 3), mul_left_comm]
    _ ≤ 3 ^ Module.finrank ℝ E * M := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans (Finset.sum_le_sum fun i hi => hhot i (hd hi)) (hpack d hd hdis)

/-- The open superlevel set of uncentered maximal density. The reference measure
is `ν` and `μ` is the finite signal measure. -/
def level (μ : Measure E) (T : ℝ) : Set E :=
  {x | ∃ c : E, ∃ r : ℝ, 0 < r ∧ x ∈ ball c r ∧ T * ν.real (ball c r) < μ.real (ball c r)}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem isOpen_level (μ : Measure E) (T : ℝ) : IsOpen (level ν μ T) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨c,r,hr,hx,h⟩
  exact ⟨ball c r, fun y hy => ⟨c,r,hr,hy,h⟩, isOpen_ball, hx⟩

/-- Weak maximal estimate for every finite positive Borel measure. The left
side is an extended real, so finiteness is proved by the inequality itself. -/
theorem maximal_weak (μ : Measure E) [IsFiniteMeasure μ] {T : ℝ} (hT : 0 < T) :
    ν (level ν μ T) ≤ ENNReal.ofReal (3 ^ Module.finrank ℝ E * μ.real univ / T) := by
  let W := {b : E × ℝ // 0 < b.2 ∧ T * ν.real (ball b.1 b.2) < μ.real (ball b.1 b.2)}
  let c : W → E := fun b => b.val.1
  let r : W → ℝ := fun b => b.val.2
  rw [(isOpen_level ν μ T).measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hk => ?_
  have sub : K ⊆ ⋃ b : W, ball (c b) (r b) := by
    intro x hx
    obtain ⟨y,t,ht,hxt,hh⟩ := hK hx
    exact Set.mem_iUnion.mpr ⟨⟨(y,t),ht,hh⟩,hxt⟩
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover (fun b : W => ball (c b) (r b))
    (fun _ => isOpen_ball) sub
  have pack (d : Finset W) (_ : d ⊆ s)
      (h : (d : Set W).PairwiseDisjoint (fun i => ball (c i) (r i))) :
      ∑ i ∈ d, μ.real (ball (c i) (r i)) ≤ μ.real univ := by
    rw [← measureReal_biUnion_finset h (fun _ _ => isOpen_ball.measurableSet)]
    exact measureReal_mono (Set.subset_univ _)
  have bound := finite_weak ν s c r μ.real hT.le
    (fun i _ => i.property.1) (fun i _ => i.property.2.le) pack hs
  rw [← ENNReal.ofReal_toReal (hk.measure_lt_top.ne : ν K ≠ ∞)]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hT).mpr bound)

theorem maximal_weak_real (μ : Measure E) [IsFiniteMeasure μ] {T : ℝ} (hT : 0 < T) :
    ν.real (level ν μ T) ≤ 3 ^ Module.finrank ℝ E * μ.real univ / T :=
  ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (mul_nonneg (by positivity) measureReal_nonneg) hT.le)
    (maximal_weak ν μ hT)

omit [BorelSpace E] in
theorem mem_level_iff (μ : Measure E) (T : ℝ) (x : E) :
    x ∈ level ν μ T ↔ ∃ c : E, ∃ r : ℝ, 0 < r ∧ x ∈ ball c r ∧
      T < μ.real (ball c r) / ν.real (ball c r) := by
  constructor
  · rintro ⟨c,r,hr,hx,h⟩
    exact ⟨c,r,hr,hx,(lt_div_iff₀ (ball_real_pos ν c hr)).mpr h⟩
  · rintro ⟨c,r,hr,hx,h⟩
    exact ⟨c,r,hr,hx,(lt_div_iff₀ (ball_real_pos ν c hr)).mp h⟩

omit [BorelSpace E] in
theorem average_le_of_notMem_level {μ : Measure E} {T r : ℝ} {c x : E}
    (hx : x ∉ level ν μ T) (hr : 0 < r) (hb : x ∈ ball c r) :
    μ.real (ball c r) / ν.real (ball c r) ≤ T :=
  not_lt.mp fun h => hx ((mem_level_iff ν μ T x).2 ⟨c,r,hr,hb,h⟩)

end Critical.Cover
