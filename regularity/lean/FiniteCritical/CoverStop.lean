import FiniteCritical.CoverMax

/-! Stopping at the first cold triple and testing all images together.

Starting at a hot source ball, triple its radius until the first non-hot ball.
The preceding hot ball is the one used for greedy extraction. The whole ball
from each rejected row lies in a selected triple. On the receiving side a
single finite weak estimate is applied to the product of row and map indices.
-/

namespace Critical.Cover
open Set Metric MeasureTheory
open scoped Classical

variable {E I G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure]

/-- A hot ball of radius below one with a non-hot triple enlargement. -/
def Stopped (m : Set E → ℝ) (T : ℝ) (x : E) (R : ℝ) : Prop :=
  0 < R ∧ R < 1 ∧ T * ν.real (ball x R) < m (ball x R) ∧
    m (ball x (3*R)) ≤ T * ν.real (ball x (3*R))

theorem stop_radius (m : Set E → ℝ) {D T : ℝ} (hm : ∀ B, m B ≤ D)
    (hT : 0 ≤ T) (hunit : D ≤ T * ν.real (ball 0 1)) (x : E)
    {r : ℝ} (hr : 0 < r) (hhot : T * ν.real (ball x r) < m (ball x r)) :
    ∃ R, r ≤ R ∧ Stopped ν m T x R := by
  have cold (a : ℝ) (ha : 1 ≤ a) : m (ball x a) ≤ T * ν.real (ball x a) := by
    refine le_trans (hm _) (le_trans hunit (mul_le_mul_of_nonneg_left ?_ hT))
    rw [← Measure.addHaar_real_ball_center ν x 1]
    exact measureReal_mono (ball_subset_ball ha) measure_ball_lt_top.ne
  let P : ℕ → Prop := fun k =>
    m (ball x (3^k*r)) ≤ T * ν.real (ball x (3^k*r))
  have hit : ∃ k, P k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1/r) (by norm_num : (1:ℝ) < 3)
    exact ⟨k, cold _ ((div_lt_iff₀ hr).mp hk).le⟩
  have hn : Nat.find hit ≠ 0 := by
    intro e
    have h := Nat.find_spec hit
    rw [e] at h
    exact hhot.not_ge (by simpa [P] using h)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hp : T * ν.real (ball x (3^k*r)) < m (ball x (3^k*r)) :=
    not_le.mp (Nat.find_min hit (by rw [hk]; exact Nat.lt_succ_self _))
  refine ⟨3^k*r, le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num)), ?_, ?_, hp, ?_⟩
  · positivity
  · exact lt_of_not_ge (fun he => hp.not_ge (cold _ he))
  · have h := Nat.find_spec hit
    rw [hk] at h
    simpa [P, pow_succ', mul_assoc] using h

theorem stopped_cover (m : Set E → ℝ) {D T : ℝ} (hm : ∀ B, m B ≤ D)
    (hT : 0 ≤ T) (hunit : D ≤ T * ν.real (ball 0 1))
    (s : Finset I) (c : I → E) (r : I → ℝ)
    (hr : ∀ i ∈ s, 0 < r i)
    (hhot : ∀ i ∈ s, T * ν.real (ball (c i) (r i)) < m (ball (c i) (r i))) :
    ∃ (d : Finset I) (R : I → ℝ), d ⊆ s ∧
      (d : Set I).PairwiseDisjoint (fun i => ball (c i) (R i)) ∧
      (∀ i ∈ d, Stopped ν m T (c i) (R i)) ∧
      ∀ i ∈ s, ∃ j ∈ d, ball (c i) (r i) ⊆ ball (c j) (3 * R j) := by
  have stop (i : I) : ∃ R, i ∈ s → r i ≤ R ∧ Stopped ν m T (c i) R := by
    by_cases hi : i ∈ s
    · obtain ⟨R,h⟩ := stop_radius ν m hm hT hunit (c i) (hr i hi) (hhot i hi)
      exact ⟨R,fun _ => h⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  let R : I → ℝ := fun i => Classical.choose (stop i)
  have hR (i : I) (hi : i ∈ s) : r i ≤ R i ∧ Stopped ν m T (c i) (R i) :=
    Classical.choose_spec (stop i) hi
  obtain ⟨d,hd,he,hc⟩ := extract s c R (fun i hi => (hR i hi).2.1)
  refine ⟨d,R,hd,he,fun i hi => (hR i (hd hi)).2,?_⟩
  intro i hi
  obtain ⟨j,hj,hij⟩ := hc i hi
  exact ⟨j,hj,(ball_subset_ball (hR i hi).1).trans hij⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
/-- The image of a ball of positive radius lies in the twice-radius ball. -/
theorem ball_mapsTo {f : E → E} (h : ∀ x y, dist (f x) (f y) ≤ 2 * dist x y)
    (c : E) (r : ℝ) : MapsTo f (ball c r) (ball (f c) (2*r)) := by
  intro x hx
  exact mem_ball.mpr ((h x c).trans_lt
    (mul_lt_mul_of_pos_left (mem_ball.mp hx) (by norm_num)))

/-- Test the entire union of receiving balls simultaneously.
The constant is independent of both cardinalities. -/
theorem image_weak [Fintype G] (maps : G → E → E)
    (hlip : ∀ g x y, dist (maps g x) (maps g y) ≤ 2 * dist x y)
    (d : Finset I) (c : I → E) (r : I → ℝ)
    {t : Finset E} {w : E → ℝ}
    (hw : ∀ x ∈ t, 0 ≤ w x) (hn : (∑ x ∈ t, w x) = 1)
    {T D : ℝ} (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hr : ∀ i ∈ d, 0 < r i)
    (hhot : ∀ i ∈ d, ∀ g, T * ν.real (ball (c i) (r i)) ≤
      D * mass t w (ball (maps g (c i)) (2*r i))) :
    T * ν.real (⋃ g, maps g '' (⋃ i ∈ d, ball (c i) (r i))) ≤
      6 ^ Module.finrank ℝ E * D := by
  let a := d ×ˢ (Finset.univ : Finset G)
  let p : I × G → E := fun z => maps z.2 (c z.1)
  let R : I × G → ℝ := fun z => 2*r z.1
  let M := 2 ^ Module.finrank ℝ E * D
  have hM : 0 ≤ M := by unfold M; positivity
  have cover : (⋃ g, maps g '' (⋃ i ∈ d, ball (c i) (r i))) ⊆
      ⋃ z ∈ a, ball (p z) (R z) := by
    intro x hx
    obtain ⟨g,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨i,hi,hyi⟩ := Set.mem_iUnion₂.mp hy
    exact Set.mem_iUnion₂.mpr ⟨(i,g), Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,
      ball_mapsTo (hlip g) _ _ hyi⟩
  have pos (z : I × G) (hz : z ∈ a) : 0 < R z :=
    mul_pos (by norm_num) (hr _ (Finset.mem_product.mp hz).1)
  have hot (z : I × G) (hz : z ∈ a) :
      T * ν.real (ball (p z) (R z)) ≤ M * mass t w (ball (p z) (R z)) := by
    dsimp only [R,p,M]
    rw [ball_scale ν (c z.1) _ (by norm_num : (0:ℝ) < 2), mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hhot _ (Finset.mem_product.mp hz).1 z.2) (by positivity)
  have pack (s : Finset (I × G)) (_ : s ⊆ a)
      (h : (s : Set (I × G)).PairwiseDisjoint (fun z => ball (p z) (R z))) :
      ∑ z ∈ s, M * mass t w (ball (p z) (R z)) ≤ M := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (mass_packing hw hn s _ h) hM).trans_eq (mul_one _)
  have e := finite_weak ν a p R (fun B => M * mass t w B) hT pos hot pack cover
  refine e.trans_eq ?_
  unfold M
  rw [← mul_assoc, ← mul_pow, show (3:ℝ) * 2 = 6 by norm_num]

end Critical.Cover
