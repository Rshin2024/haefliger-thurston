import FiniteCritical.CoverStop

/-! Geometric dual bound for spatial assignment.

This is the stopping argument of Perfectness, section "An assignment lemma at
all spatial scales". The proof uses enclosing open balls for the input cells,
so closed-cell boundaries count exactly. The volume budget concerns those
enclosing balls, while the overlap bound concerns the original cells.

For a threshold T and a family expanding small open sets by L, the bound
is T V + 18^n D / L. Here n is the real dimension, V is the total volume of
the input enclosing balls, and D is the overlap bound. No constant depends on
the number of maps or the number of scales.
-/

namespace Critical.Cover

open MeasureTheory Set Metric
open scoped Classical ENNReal

variable {E Q G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure]

/-- The form of (5) used here. Open test sets suffice. -/
def Expands (maps : G → E → E) (L v₀ : ℝ) : Prop :=
  ∀ S : Set E, IsOpen S → S ⊆ closedBall 0 2 → ν.real S ≤ v₀ →
    L * ν.real S ≤ ν.real (⋃ g, maps g '' S)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] in
theorem charge_univ {s : Finset Q} {cell : Q → Set E} {u : Q → ℝ} :
    charge s cell u univ = ∑ q ∈ s, u q := by
  simp [charge]

section High

variable [Fintype G] [Nonempty G] {maps : G → E → E}
    {D T L v₀ : ℝ} {cell : Q → Set E} {s : Finset Q}
    {t : Finset E} {w : E → ℝ} {u : Q → ℝ}

omit [Nonempty G] in
/-- Source charge on a disjoint stopped family, estimated once on the source
and again after testing all the receiving balls. -/
theorem stopped_volume
    (hT : 0 < T) (hL : 0 < L) (htiny : D ≤ T * v₀)
    (hD : 0 ≤ D) (hover : Overlap cell D)
    (hexp : Expands ν maps L v₀)
    (hinj : ∀ g, Function.Injective (maps g))
    (hlip : ∀ g x y, dist (maps g x) (maps g y) ≤ 2 * dist x y)
    (hw : ∀ x ∈ t, 0 ≤ w x) (hn : (∑ x ∈ t, w x) = 1)
    (hu : ∀ q ∈ s, 0 ≤ u q)
    (hmass : ∑ q ∈ s, u q ≤ D)
    (hrow : ∀ q ∈ s, ∀ g, u q ≤ mass t w (maps g '' cell q))
    (hne : ∀ q ∈ s, (cell q).Nonempty)
    (d : Finset Q) (c : Q → E) (R : Q → ℝ)
    (hc : ∀ q ∈ d, c q ∈ closedBall 0 1)
    (hdis : (d : Set Q).PairwiseDisjoint (fun q => ball (c q) (R q)))
    (hstop : ∀ q ∈ d, Stopped ν (charge s cell u) T (c q) (R q)) :
    T * ν.real (⋃ i ∈ d, ball (c i) (R i)) ≤ 6 ^ Module.finrank ℝ E * D / L := by
  let B := fun i => ball (c i) (R i)
  let S := ⋃ i ∈ d, B i
  have hopen : IsOpen S := isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_ball))
  have hsub : S ⊆ closedBall 0 2 := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp hx
    have hci : dist (c i) 0 ≤ 1 := mem_closedBall.mp (hc i hi)
    have hd : dist x (c i) < R i := mem_ball.mp hxi
    exact mem_closedBall.mpr (by linarith [dist_triangle x (c i) 0, (hstop i hi).2.1])
  have safe : T * ν.real S ≤ D := by
    change T * ν.real (⋃ i ∈ d, ball (c i) (R i)) ≤ D
    rw [measureReal_biUnion_finset hdis (fun _ _ => isOpen_ball.measurableSet)
        (fun _ _ => measure_ball_lt_top.ne), Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun i hi => (hstop i hi).2.2.1.le) ?_
    exact (charge_packing hu hne d _ hdis).trans hmass
  have tiny : ν.real S ≤ v₀ := le_of_mul_le_mul_left (safe.trans htiny) hT
  have hot (i : Q) (hi : i ∈ d) (g : G) : T * ν.real (ball (c i) (R i)) ≤
      D * mass t w (ball (maps g (c i)) (2*R i)) := by
    exact (hstop i hi).2.2.1.le.trans
      (charge_le_mass hw hD hover (hinj g) (fun q hq => hrow q hq g)
        (ball_mapsTo (hlip g) (c i) (R i)))
  apply (le_div_iff₀' hL).mpr
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hexp S hopen hsub tiny) hT.le).trans
    (image_weak ν maps hlip d c R hw hn hT.le hD (fun i hi => (hstop i hi).1) hot)

/-- Bound the sum of row weights whose starting ball already witnesses high
density. Enlargement is by discrete factors of three. -/
theorem high_rows
    (hT : 0 < T) (hL : 0 < L) (htiny : D ≤ T * v₀)
    (hunit : D ≤ T * ν.real (ball 0 1))
    (hD : 0 ≤ D) (hover : Overlap cell D)
    (hexp : Expands ν maps L v₀)
    (hinj : ∀ g, Function.Injective (maps g))
    (hlip : ∀ g x y, dist (maps g x) (maps g y) ≤ 2 * dist x y)
    (hw : ∀ x ∈ t, 0 ≤ w x) (hn : (∑ x ∈ t, w x) = 1)
    (hu : ∀ q ∈ s, 0 ≤ u q)
    (hrow : ∀ q ∈ s, ∀ g, u q ≤ mass t w (maps g '' cell q))
    (hne : ∀ q ∈ s, (cell q).Nonempty)
    (c : Q → E) (r : Q → ℝ) (hc : ∀ q ∈ s, c q ∈ closedBall 0 1)
    (hr : ∀ q ∈ s, 0 < r q) (hb : ∀ q ∈ s, cell q ⊆ ball (c q) (r q))
    (a : Finset Q) (ha : a ⊆ s)
    (hh : ∀ q ∈ a, T * ν.real (ball (c q) (r q)) < u q) :
    ∑ q ∈ a, u q ≤ 18 ^ Module.finrank ℝ E * D / L := by
  have hmass : ∑ q ∈ s, u q ≤ D := by
    let g : G := Classical.arbitrary G
    have e := charge_le_mass hw hD hover (hinj g) (fun q hq => hrow q hq g)
      (show MapsTo (maps g) univ univ from fun _ _ => Set.mem_univ _)
    rwa [charge_univ, mass_univ hn, mul_one] at e
  have bound (B : Set E) : charge s cell u B ≤ D := (charge_le_sum hu B).trans hmass
  have hot (q : Q) (hq : q ∈ a) :
      T * ν.real (ball (c q) (r q)) < charge s cell u (ball (c q) (r q)) :=
    (hh q hq).trans_le (charge_single hu (ha hq) (hb q (ha hq)))
  obtain ⟨d,R,hd,hdis,hstop,hcov⟩ := stopped_cover ν _ bound hT.le hunit
    a c r (fun q hq => hr q (ha hq)) hot
  have big := stopped_volume ν hT hL htiny hD hover hexp hinj hlip hw hn hu hmass hrow
    hne d c R (fun i hi => hc i (ha (hd hi))) hdis hstop
  rw [measureReal_biUnion_finset hdis (fun _ _ => isOpen_ball.measurableSet)
    (fun _ _ => measure_ball_lt_top.ne)] at big
  calc
    ∑ q ∈ a, u q ≤ ∑ i ∈ d, charge s cell u (ball (c i) (3*R i)) := by
      refine charge_cover hu ha d _ ?_
      intro q hq
      obtain ⟨i,hi,hqi⟩ := hcov q hq
      exact ⟨i,hi,(hb q (ha hq)).trans hqi⟩
    _ ≤ ∑ i ∈ d, T * ν.real (ball (c i) (3*R i)) :=
      Finset.sum_le_sum fun i hi => (hstop i hi).2.2.2
    _ = 3 ^ Module.finrank ℝ E * (T * ∑ i ∈ d, ν.real (ball (c i) (R i))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ball_scale ν (c i) (c i) (by norm_num : (0 : ℝ) < 3), mul_left_comm]
    _ ≤ 3 ^ Module.finrank ℝ E * (6 ^ Module.finrank ℝ E * D / L) :=
      mul_le_mul_of_nonneg_left big (by positivity)
    _ = 18 ^ Module.finrank ℝ E * D / L := by
      rw [← mul_div_assoc, ← mul_assoc, ← mul_pow, show (3:ℝ) * 6 = 18 by norm_num]

end High

section Dual

variable [Fintype G] [Nonempty G] {maps : G → E → E}
    {D T L v₀ θ : ℝ} {cell : Q → Set E}

/-- The finite dual estimate with all constants explicit. In particular, the
bound holds for the minimum of each row under every finite probability. -/
theorem finite_dual
    (hT : 0 < T) (hL : 0 < L) (htiny : D ≤ T * v₀)
    (hunit : D ≤ T * ν.real (ball 0 1))
    (hD : 0 ≤ D) (hover : Overlap cell D)
    (hexp : Expands ν maps L v₀)
    (hinj : ∀ g, Function.Injective (maps g))
    (hlip : ∀ g x y, dist (maps g x) (maps g y) ≤ 2 * dist x y)
    (s : Finset Q) (t : Finset E) (w : E → ℝ)
    (hw : ∀ x ∈ t, 0 ≤ w x) (hn : (∑ x ∈ t, w x) = 1)
    (u : Q → ℝ) (hu : ∀ q ∈ s, 0 ≤ u q)
    (hrow : ∀ q ∈ s, ∀ g, u q ≤ mass t w (maps g '' cell q))
    (hne : ∀ q ∈ s, (cell q).Nonempty)
    (c : Q → E) (r : Q → ℝ) (hc : ∀ q ∈ s, c q ∈ closedBall 0 1)
    (hr : ∀ q ∈ s, 0 < r q) (hb : ∀ q ∈ s, cell q ⊆ ball (c q) (r q)) :
    ∑ q ∈ s, u q ≤ T * (∑ q ∈ s, ν.real (ball (c q) (r q))) +
      18 ^ Module.finrank ℝ E * D / L := by
  let high := fun q => T * ν.real (ball (c q) (r q)) < u q
  have hbig := high_rows ν hT hL htiny hunit hD hover hexp hinj hlip hw hn hu hrow
    hne c r hc hr hb (s.filter high) (Finset.filter_subset _ _)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have hsmall : ∑ q ∈ s with ¬ high q, u q ≤ T * ∑ q ∈ s, ν.real (ball (c q) (r q)) := by
    rw [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun q => ¬ high q) s)
      (fun _ _ _ => mul_nonneg hT.le measureReal_nonneg))
    exact Finset.sum_le_sum fun _ h => not_lt.mp (Finset.mem_filter.mp h).2
  conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not s high u, add_comm]
  exact add_le_add hsmall hbig

/-- The exact interface consumed by the minimax theorem. -/
theorem dual_of_volume {V : ℝ}
    (hT : 0 < T) (hL : 0 < L) (htiny : D ≤ T * v₀)
    (hunit : D ≤ T * ν.real (ball 0 1))
    (hD : 0 ≤ D) (hover : Overlap cell D)
    (hexp : Expands ν maps L v₀)
    (hinj : ∀ g, Function.Injective (maps g))
    (hlip : ∀ g x y, dist (maps g x) (maps g y) ≤ 2 * dist x y)
    (hne : ∀ q, (cell q).Nonempty)
    (c : Q → E) (r : Q → ℝ) (hc : ∀ q, c q ∈ closedBall 0 1)
    (hr : ∀ q, 0 < r q) (hb : ∀ q, cell q ⊆ ball (c q) (r q))
    (hvol : ∀ s : Finset Q, ∑ q ∈ s, ν.real (ball (c q) (r q)) ≤ V)
    (hcost : T * V + 18 ^ Module.finrank ℝ E * D / L ≤ θ) :
    Critical.Allocation.DualBound (fun q g => maps g '' cell q) θ := by
  intro s t w hw hn u hu hrow
  have he := finite_dual ν hT hL htiny hunit hD hover hexp hinj hlip s t w hw hn u hu
    hrow (fun q _ => hne q) c r (fun q _ => hc q) (fun q _ => hr q) (fun q _ => hb q)
  exact he.trans ((add_le_add_left (mul_le_mul_of_nonneg_left (hvol s) hT.le) _).trans hcost)

open scoped Function in
/-- Disjoint source balls inside a bounded region give the required budget for
any fixed enlargement of the balls. -/
theorem enlarged_volume {O : Set E} (hO : O ⊆ closedBall (0:E) 1)
    (c : Q → E) (r : Q → ℝ)
    (hballs : ∀ q, ball (c q) (r q) ⊆ O)
    (hdis : Pairwise (Disjoint on fun q => ball (c q) (r q)))
    {k : ℝ} (hk : 0 < k) (s : Finset Q) :
    ∑ q ∈ s, ν.real (ball (c q) (k*r q)) ≤ k ^ Module.finrank ℝ E * ν.real O := by
  have hfinite : ν O ≠ ∞ := ((measure_mono hO).trans_lt measure_closedBall_lt_top).ne
  have sub : (⋃ q ∈ s, ball (c q) (r q)) ⊆ O :=
    Set.iUnion₂_subset (fun q _ => hballs q)
  have hd : (s : Set Q).PairwiseDisjoint (fun q => ball (c q) (r q)) :=
    fun _ _ _ _ ne => hdis ne
  calc
    ∑ q ∈ s, ν.real (ball (c q) (k*r q)) =
        ∑ q ∈ s, k ^ Module.finrank ℝ E * ν.real (ball (c q) (r q)) :=
      Finset.sum_congr rfl fun q _ => ball_scale ν (c q) (c q) hk _
    _ ≤ k ^ Module.finrank ℝ E * ν.real O := by
      rw [← Finset.mul_sum, ← measureReal_biUnion_finset hd
        (fun _ _ => isOpen_ball.measurableSet) (fun _ _ => measure_ball_lt_top.ne)]
      exact mul_le_mul_of_nonneg_left (measureReal_mono sub hfinite) (pow_nonneg hk.le _)

open scoped Function in
/-- Choose the volume threshold once the maps and expansion threshold are
fixed. Admissible cells may be closed fivefold balls or any nonempty sets
contained in the open sixfold balls. -/
theorem dual_of_packing_uniform
    (hD : 0 ≤ D) (hθ : 0 < θ) (hL : 0 < L) (hv₀ : 0 < v₀)
    (hexp : Expands ν maps L v₀)
    (hcost : 18 ^ Module.finrank ℝ E * D / L ≤ θ / 2)
    (hinj : ∀ g, Function.Injective (maps g))
    (hlip : ∀ g x y, dist (maps g x) (maps g y) ≤ 2 * dist x y) :
    ∃ v₁ : ℝ, 0 < v₁ ∧
      ∀ (O : Set E), O ⊆ closedBall 0 1 → ν.real O ≤ v₁ →
      ∀ (Q : Type*) (cell : Q → Set E) (c : Q → E) (r : Q → ℝ),
      Overlap cell D →
      (∀ q, (cell q).Nonempty) →
      (∀ q, c q ∈ closedBall 0 1) →
      (∀ q, 0 < r q) →
      (∀ q, cell q ⊆ ball (c q) (6*r q)) →
      (∀ q, ball (c q) (r q) ⊆ O) →
      Pairwise (Disjoint on fun q => ball (c q) (r q)) →
      Critical.Allocation.DualBound (fun q g => maps g '' cell q) θ := by
  have h₁ := ball_real_pos ν 0 (by norm_num : (0:ℝ) < 1)
  let T := max 1 (max (D/v₀) (D/ν.real (ball 0 1)))
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have htiny : D ≤ T * v₀ := (div_le_iff₀ hv₀).mp
    ((le_max_left _ _).trans (le_max_right _ _))
  have hunit : D ≤ T * ν.real (ball 0 1) := (div_le_iff₀ h₁).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  let k := (6:ℝ) ^ Module.finrank ℝ E
  have hk : 0 < k := by unfold k; positivity
  refine ⟨θ / 2 / (T*k), by positivity, ?_⟩
  intro O hO hvol I A c r hover hne hc hr hb hballs hdis
  refine dual_of_volume ν (V := k * ν.real O) hT hL htiny hunit hD hover hexp hinj hlip
    hne c (fun q => 6*r q) hc (fun q => mul_pos (by norm_num) (hr q)) hb ?_ ?_
  · exact enlarged_volume ν hO c r hballs hdis (by norm_num : (0:ℝ) < 6)
  · have hhalf := (le_div_iff₀' (mul_pos hT hk)).mp hvol
    rw [← mul_assoc]
    exact (add_le_add hhalf hcost).trans_eq (add_halves _)

open scoped Function in
/-- Fixed row index type specialization of the uniform volume estimate. -/
theorem dual_of_packing
    (hD : 0 ≤ D) (hθ : 0 < θ) (hL : 0 < L) (hv₀ : 0 < v₀)
    (hexp : Expands ν maps L v₀)
    (hcost : 18 ^ Module.finrank ℝ E * D / L ≤ θ / 2)
    (hinj : ∀ g, Function.Injective (maps g))
    (hlip : ∀ g x y, dist (maps g x) (maps g y) ≤ 2 * dist x y) :
    ∃ v₁ : ℝ, 0 < v₁ ∧
      ∀ (O : Set E), O ⊆ closedBall 0 1 → ν.real O ≤ v₁ →
      ∀ (cell : Q → Set E) (c : Q → E) (r : Q → ℝ),
      Overlap cell D →
      (∀ q, (cell q).Nonempty) →
      (∀ q, c q ∈ closedBall 0 1) →
      (∀ q, 0 < r q) →
      (∀ q, cell q ⊆ ball (c q) (6*r q)) →
      (∀ q, ball (c q) (r q) ⊆ O) →
      Pairwise (Disjoint on fun q => ball (c q) (r q)) →
      Critical.Allocation.DualBound (fun q g => maps g '' cell q) θ := by
  obtain ⟨v₁,hv₁,go⟩ := dual_of_packing_uniform ν hD hθ hL hv₀ hexp hcost hinj hlip
  exact ⟨v₁,hv₁,fun O hO hvol => go O hO hvol Q⟩

end Dual

/-- Pick the expansion factor before selecting any maps or small-set threshold. -/
theorem choose_factor (n : ℕ) (D : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ L : ℝ, 1 < L ∧ 18 ^ n * D / L ≤ θ / 2 := by
  let L := max 2 (18 ^ n * D / (θ/2))
  have hL : 1 < L := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_left _ _)
  refine ⟨L, hL, (div_le_iff₀ (zero_lt_one.trans hL)).mpr ?_⟩
  rw [mul_comm (θ / 2) L]
  exact (div_le_iff₀ (by positivity : 0 < θ / 2)).mp (le_max_right _ _)

/-- Recover the literal minimum formulation for finitely supported probabilities. -/
theorem sum_min_le {X : Type*} [Fintype G] [Nonempty G] {θ : ℝ}
    {S : Q → G → Set X} (h : Critical.Allocation.DualBound S θ)
    (s : Finset Q) (t : Finset X) (w : X → ℝ)
    (hw : ∀ x ∈ t, 0 ≤ w x) (hn : (∑ x ∈ t, w x) = 1) :
    (∑ q ∈ s, Finset.univ.inf' Finset.univ_nonempty (fun g => mass t w (S q g))) ≤ θ := by
  apply h s t w hw hn
  · intro q _
    apply Finset.le_inf'
    intro g _
    apply Finset.sum_nonneg
    intro x hx
    by_cases he : x ∈ S q g
    · rw [Set.indicator_of_mem he]
      exact hw x hx
    · rw [Set.indicator_of_notMem he]
  · exact fun q _ g => Finset.inf'_le (fun i => mass t w (S q i)) (Finset.mem_univ g)

end Critical.Cover
