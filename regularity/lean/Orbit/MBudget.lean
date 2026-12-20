import Orbit.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Summable displacement bounds and disjoint supports in the ambient dimension -/
namespace HTOrbit.M

lemma small_one {d : Shape} {a : ℝ} (h : 0 ≤ a) : Critical.Small (d.d+1) 1 a (1 : D d) := by
  refine ⟨Critical.Shift.Supported.one _, contDiff_id, contDiff_id, ?_⟩
  change FiniteOrderTools.Rapid.Size ((id : E d → E d) - id) (d.d+1) a
  rw [sub_self]
  intro x i _
  simpa only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero] using h

/-- A summable displacement allowance controlling each map and its inverse. -/
theorem budget {d : Shape} (δ : ℝ) (hδ : 0 < δ) :
    ∃ (v w : ℕ → ℝ), (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
      Summable w ∧ (∑' i, w i) ≤ min δ 1 ∧
      ∀ (i : ℕ) (f : D d), Critical.Small (d.d+1) 1 (v i) f →
        Critical.Small (d.d+1) 1 (w i) f ∧ Critical.Small (d.d+1) 1 (w i) f⁻¹ := by
  let t := min δ 1
  let c := 2 * Critical.Calculus.cost (d.d+1)
  let w (i : ℕ) := t / 2 / 2 ^ i
  have ht : 0 < t := lt_min hδ zero_lt_one
  have hc : 1 ≤ c :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (Critical.Calculus.cost_ge (d.d+1))
  have hc' : 0 < c := zero_lt_one.trans_le hc
  have hw (i : ℕ) : 0 < w i :=
    div_pos (div_pos ht (by norm_num)) (pow_pos (by norm_num) i)
  have hs : HasSum w t := hasSum_geometric_two' t
  refine ⟨fun i => w i / c, w, fun i => div_pos (hw i) hc', hw, hs.summable,
    hs.tsum_eq.le, ?_⟩
  intro i f hf
  have hi : w i ≤ 1 := by
    have hu : t / 2 ≤ t := div_le_self ht.le (by norm_num)
    exact (div_le_self (div_pos ht (by norm_num)).le (one_le_pow₀ (by norm_num))).trans
      (hu.trans (min_le_right δ 1))
  have he : 2 * Critical.Calculus.cost (d.d+1) * (w i / c) = w i :=
    mul_div_cancel₀ _ hc'.ne'
  exact ⟨hf.mono le_rfl (div_le_self (hw i).le hc),
    (hf.inv (he.le.trans hi)).mono le_rfl he.le⟩

/-- Disjoint closed balls along the first axis, with all radii positive. -/
theorem balls {d : Shape} : ∃ (x : ℕ → E d) (r : ℕ → ℝ),
    (∀ i, 0 < r i) ∧ (∀ i, ‖x i‖ + r i ≤ 1) ∧
    Pairwise (fun i j => Disjoint (Metric.closedBall (x i) (r i))
      (Metric.closedBall (x j) (r j))) := by
  let a (i : ℕ) := (1 / 2 : ℝ) ^ i
  let x (i : ℕ) := (a i / 2) • basis (d := d) 0
  let r (i : ℕ) := a i / 8
  have ha (i : ℕ) : 0 < a i := pow_pos (by norm_num) i
  have hu (i : ℕ) : a i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have he : ‖basis (d := d) 0‖ = 1 := by simp [basis]
  have hx (i : ℕ) : ‖x i‖ = a i / 2 := by
    dsimp only [x]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (ha i).le (by norm_num)), he, mul_one]
  have sep {i j : ℕ} (h : i < j) :
      Disjoint (Metric.closedBall (x i) (r i)) (Metric.closedBall (x j) (r j)) := by
    have hs : a j ≤ a i * (1 / 2 : ℝ) := by
      simpa only [a, pow_succ] using
        (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num) (show i+1 ≤ j from h))
    apply Metric.closedBall_disjoint_closedBall
    rw [dist_eq_norm]
    apply lt_of_lt_of_le _ (norm_sub_norm_le (x i) (x j))
    rw [hx, hx]
    dsimp only [r]
    linarith only [ha i, hs]
  refine ⟨x, r, fun i => div_pos (ha i) (by norm_num), ?_, ?_⟩
  · intro i
    rw [hx]
    dsimp only [r]
    linarith only [hu i]
  · intro i j hij
    exact (lt_or_gt_of_ne hij).elim sep (fun h => (sep h).symm)

end HTOrbit.M

