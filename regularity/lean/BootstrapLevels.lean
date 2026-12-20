import BootstrapArray

/-!
# Compression levels

A discounted envelope with discount 2 implements the choice in the
section on levels for simultaneous compression. We prove two-sided
growth even after rounding, the two little-o conditions, and the exact
prescribed first integer level in each sufficiently late row.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace HaefligerThurston.Bootstrap

namespace Discount

def gap (i j : ℕ) := (i-j) + (j-i)
def term (u : ℕ → ℝ) (i j : ℕ) := u j / (2:ℝ)^(gap i j)
def envelope (u : ℕ → ℝ) (i : ℕ) := max (1/(2:ℝ)^i) (⨆ j, term u i j)

variable {u : ℕ → ℝ}

lemma positive (u : ℕ → ℝ) (i : ℕ) : 0 < envelope u i :=
  lt_of_lt_of_le (by positivity : (0:ℝ) < 1 / 2^i) (le_max_left _ _)

lemma term_le (nn : ∀ j, 0 ≤ u j) (i j : ℕ) : term u i j ≤ u j :=
  div_le_self (nn j) (one_le_pow₀ (by norm_num))

lemma support (nn : ∀ j, 0 ≤ u j) (lim : Tendsto u atTop (𝓝 0)) (i j : ℕ) :
    term u i j ≤ envelope u i := by
  obtain ⟨C,hC⟩ := lim.bddAbove_range
  have bd : BddAbove (Set.range (term u i)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨k,rfl⟩
    exact (term_le nn _ _).trans (hC (Set.mem_range_self k))
  exact (le_ciSup bd j).trans (le_max_right _ _)

lemma dominates (nn : ∀ j, 0 ≤ u j) (lim : Tendsto u atTop (𝓝 0)) (i : ℕ) :
    u i ≤ envelope u i := by
  simpa [term, gap] using support nn lim i i

lemma small (nn : ∀ j, 0 ≤ u j) (h : ∀ j, u j ≤ 1) (i : ℕ) :
    envelope u i ≤ 1 :=
  max_le (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))
    (ciSup_le fun j => (term_le nn i j).trans (h j))

private lemma shift {x : ℝ} (nn : 0 ≤ x) {a b : ℕ} (step : b ≤ a+1) :
    x / (2:ℝ)^a ≤ 2 * (x / (2:ℝ)^b) := by
  calc
    _ = 2 * (x / (2:ℝ)^(a+1)) := by rw [pow_succ]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left nn (by positivity)
      (pow_le_pow_right₀ (by norm_num) step)) (by norm_num)

lemma adjacent (nn : ∀ j, 0 ≤ u j) (lim : Tendsto u atTop (𝓝 0))
    {i k : ℕ} (a : i ≤ k+1) (b : k ≤ i+1) : envelope u i ≤ 2*envelope u k := by
  refine max_le ((shift zero_le_one b).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))) (ciSup_le ?_)
  intro j
  have h : gap k j ≤ gap i j + 1 := by unfold gap; omega
  exact (shift (nn j) h).trans
    (mul_le_mul_of_nonneg_left (support nn lim k j) (by norm_num))

lemma tends_zero (nn : ∀ j, 0 ≤ u j) (lim : Tendsto u atTop (𝓝 0)) :
    Tendsto (envelope u) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun i =>
    ha.trans (positive u i), ?_⟩
  intro b hb
  have hhalf : 0 < b/2 := by linarith
  obtain ⟨C,hC⟩ := lim.bddAbove_range
  obtain ⟨j,hj⟩ := eventually_atTop.mp (lim.eventually_le_const hhalf)
  have geom := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    ((geom.const_div_atTop C).eventually_le_const hhalf)
  filter_upwards [eventually_ge_atTop (j+k),
    (geom.const_div_atTop 1).eventually_le_const hhalf] with i hi first
  refine lt_of_le_of_lt (max_le first (ciSup_le ?_)) (by linarith)
  intro m
  by_cases case' : j ≤ m
  · exact (term_le nn i m).trans (hj m case')
  have far : k ≤ gap i m := by unfold gap; omega
  exact (div_le_div_of_nonneg_right (hC (Set.mem_range_self m)) (by positivity)).trans
    (hk _ far)

end Discount

namespace Tower

variable {p : Parameters} (X : Tower p) (δ : ℝ)

/-- The multiplier before division by δ. -/
def raw (i : ℕ) := √(δ * X.size i)
def env := Discount.envelope (X.raw δ)
def target (i : ℕ) := X.env δ i * X.T i / δ
def level (i : ℕ) : ℕ := ⌈X.target δ i⌉₊

lemma raw_nn (i : ℕ) : 0 ≤ X.raw δ i := sqrt_nonneg _
lemma raw_limit (est : X.LocalBounds) : Tendsto (X.raw δ) atTop (𝓝 0) := by
  have lim := ((X.size_small est).const_mul δ).sqrt
  rw [mul_zero, sqrt_zero] at lim
  exact lim

lemma env_limit (est : X.LocalBounds) : Tendsto (X.env δ) atTop (𝓝 0) :=
  Discount.tends_zero (X.raw_nn δ) (X.raw_limit δ est)

lemma env_adjacent (est : X.LocalBounds) (i : ℕ) :
    X.env δ i ≤ 2 * X.env δ (i+1) ∧ X.env δ (i+1) ≤ 2 * X.env δ i :=
  ⟨Discount.adjacent (X.raw_nn δ) (X.raw_limit δ est) (by omega) (by omega),
   Discount.adjacent (X.raw_nn δ) (X.raw_limit δ est) (by omega) (by omega)⟩

lemma env_unit (small : ∀ i, δ * X.size i < 1) (i : ℕ) : X.env δ i ≤ 1 :=
  Discount.small (X.raw_nn δ) (fun j => sqrt_le_one.mpr (small j).le) i

lemma env_start : 1 ≤ X.env δ 0 :=
  le_trans (by norm_num : 1 ≤ 1/(2:ℝ)^(0:ℕ)) (le_max_left _ _)

lemma level_zero {b : ℕ} (pos : 0 < δ) (base : (b : ℝ)*δ = X.T 0)
    (small : ∀ i, δ * X.size i < 1) : X.level δ 0 = b := by
  have eq := le_antisymm (X.env_unit δ small 0) (X.env_start δ)
  unfold level target
  rw [eq, one_mul, ← base, mul_div_cancel_right₀ _ pos.ne', Nat.ceil_natCast]

lemma target_adjacent (est : X.LocalBounds) (pos : 0 < δ) (i : ℕ) :
    (p.κ/2) * X.target δ i ≤ X.target δ (i+1) ∧
    X.target δ (i+1) ≤ (2*p.κ) * X.target δ i := by
  have ⟨l,h⟩ := X.env_adjacent δ est i
  have kl := mul_le_mul_of_nonneg_right l (mul_pos p.κpos (X.time_pos i)).le
  have kh := mul_le_mul_of_nonneg_right h (mul_pos p.κpos (X.time_pos i)).le
  unfold target
  rw [X.geometric, ← mul_div_assoc, ← mul_div_assoc]
  constructor
  · exact div_le_div_of_nonneg_right (by linarith) pos.le
  · exact div_le_div_of_nonneg_right (by linarith) pos.le

lemma target_ge (est : X.LocalBounds) (pos : 0 < δ) (base : δ ≤ X.T 0)
    (large : 4 < p.κ) (i : ℕ) : 1 ≤ X.target δ i := by
  induction i with
  | zero =>
    exact (one_le_div pos).mpr
      (base.trans (le_mul_of_one_le_left (X.time_pos 0).le (X.env_start δ)))
  | succ i ih =>
    exact (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ p.κ/2) ih).trans
      (X.target_adjacent δ est pos i).1

lemma level_pos (pos : 0 < δ) (i : ℕ) : 0 < X.level δ i :=
  Nat.ceil_pos.mpr (div_pos (mul_pos (Discount.positive _ _) (X.time_pos i)) pos)

lemma level_upper (est : X.LocalBounds) (pos : 0 < δ) (base : δ ≤ X.T 0)
    (large : 4 < p.κ) (i : ℕ) : (X.level δ i : ℝ) ≤ 2 * X.target δ i := by
  have h := X.target_ge δ est pos base large i
  exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ X.target δ i)).le.trans (by linarith)

/-- The real and integer levels both grow geometrically. -/
theorem level_ratios (est : X.LocalBounds) (pos : 0 < δ) (base : δ ≤ X.T 0)
    (large : 4 < p.κ) (i : ℕ) :
    (p.κ/4) * ↑(X.level δ i) ≤ (X.level δ (i+1) : ℝ) ∧
    (X.level δ (i+1) : ℝ) ≤ 4*p.κ * ↑(X.level δ i) := by
  have ⟨l,h⟩ := X.target_adjacent δ est pos i
  have round (j : ℕ) : X.target δ j ≤ (X.level δ j : ℝ) := Nat.le_ceil _
  have upper := X.level_upper δ est pos base large
  constructor
  · linarith [round (i+1), mul_le_mul_of_nonneg_left (upper i) p.κpos.le]
  · linarith [upper (i+1), mul_le_mul_of_nonneg_left (round i) p.κpos.le]

lemma level_ratio_bound (est : X.LocalBounds) (pos : 0 < δ) (base : δ ≤ X.T 0)
    (large : 4 < p.κ) (i : ℕ) :
    (X.level δ i : ℝ) / X.T i ≤ 2 * X.env δ i / δ := by
  rw [div_le_iff₀ (X.time_pos i)]
  refine (X.level_upper δ est pos base large i).trans (le_of_eq ?_)
  unfold target
  ring

lemma expense_bound (est : X.LocalBounds) (pos : 0 < δ) (i : ℕ) :
    X.size i * X.T i / ↑(X.level δ i) ≤ X.raw δ i := by
  have le : X.raw δ i ≤ X.env δ i :=
    Discount.dominates (X.raw_nn δ) (X.raw_limit δ est) i
  have sq : X.raw δ i ^ 2 = δ * X.size i := sq_sqrt (mul_nonneg pos.le (X.size_nn i))
  have sqle : δ * X.size i ≤ X.raw δ i * X.env δ i := by
    rw [← sq, pow_two]
    exact mul_le_mul_of_nonneg_left le (X.raw_nn δ i)
  rw [div_le_iff₀ (Nat.cast_pos.mpr (X.level_pos δ pos i))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil (X.target δ i)) (X.raw_nn δ i))
  unfold target
  rw [← mul_div_assoc, le_div_iff₀ pos]
  linarith [mul_le_mul_of_nonneg_right sqle (X.time_pos i).le]

theorem levels_small (est : X.LocalBounds) (pos : 0 < δ) (base : δ ≤ X.T 0)
    (large : 4 < p.κ) :
    Tendsto (fun i => (X.level δ i : ℝ) / X.T i) atTop (𝓝 0) ∧
    Tendsto (fun i => X.size i * X.T i / ↑(X.level δ i)) atTop (𝓝 0) := by
  have lim := ((X.env_limit δ est).const_mul 2).div_const δ
  rw [mul_zero, zero_div] at lim
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun i => div_nonneg (Nat.cast_nonneg _) (X.time_pos i).le)
    (Eventually.of_forall (X.level_ratio_bound δ est pos base large)), ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (X.raw_limit δ est)
    (Eventually.of_forall fun i =>
      div_nonneg (mul_nonneg (X.size_nn i) (X.time_pos i).le) (Nat.cast_nonneg _))
    (Eventually.of_forall (X.expense_bound δ est pos))

lemma log_expense (i : ℕ) :
    log (2+X.T i) + X.w i + log ↑(X.H i) ≤ X.size i * X.T i := by
  rw [← div_le_iff₀ (X.time_pos i), add_div, add_div]
  exact add_le_add_left (add_le_add_left (X.clock_covers i) _) _

end Tower

variable {p : Parameters} {Y : ℕ → Tower p} {δ : ℕ → ℝ} {q : ℕ → ℕ}

/-- Existence of simultaneous integer levels. The two limits hold off a
finite set of pairs, with exact initial levels on all sufficiently late
rows. They need no modification of the order selection in the tower. -/
theorem simultaneous_levels (sch : Schedule Y δ q) (est : ∀ j, (Y j).LocalBounds)
    (large : 4 < p.κ) (diverges : Tendsto δ atTop atTop)
    {b : ℕ → ℕ} (pos : ∀ j, 0 < b j)
    (start : ∀ j, (b j : ℝ)*δ j = (Y j).T 0) :
    ∃ ρ : ℕ → ℕ → ℕ,
      (∀ᶠ j in atTop, ρ j 0 = b j) ∧
      (∀ j i, 0 < ρ j i ∧
        (p.κ/4) * ↑(ρ j i) ≤ (ρ j (i+1) : ℝ) ∧
        (ρ j (i+1) : ℝ) ≤ 4*p.κ * ↑(ρ j i)) ∧
      Tendsto (fun z : ℕ × ℕ => (ρ z.1 z.2 : ℝ) / (Y z.1).T z.2) cofinite (𝓝 0) ∧
      Tendsto (fun z : ℕ × ℕ =>
        (log (2+(Y z.1).T z.2) + (Y z.1).w z.2 + log ↑((Y z.1).H z.2)) /
          ↑(ρ z.1 z.2)) cofinite (𝓝 0) := by
  have base (j : ℕ) : δ j ≤ (Y j).T 0 := by
    rw [← start j]
    exact le_mul_of_one_le_left (sch.pos j).le
      (by exact_mod_cast (show 1 ≤ b j from pos j))
  have unit := sch.uniform_size est 1 zero_lt_one
  refine ⟨fun j => (Y j).level (δ j), ?_, ?_, ?_, ?_⟩
  · filter_upwards [unit] with j small
    exact (Y j).level_zero (δ j) (sch.pos j) (start j) small
  · exact fun j i => ⟨(Y j).level_pos (δ j) (sch.pos j) i,
      (Y j).level_ratios (δ j) (est j) (sch.pos j) (base j) large i⟩
  · refine limit_pairs (u := fun j i => ((Y j).level (δ j) i : ℝ) / (Y j).T i)
      (fun j i => div_nonneg (Nat.cast_nonneg _) ((Y j).time_pos i).le)
      (fun j => ((Y j).levels_small (δ j) (est j) (sch.pos j) (base j) large).1) ?_
    intro a ha
    filter_upwards [unit, (tendsto_order.mp (diverges.const_div_atTop 2)).2 a ha]
      with j small enough
    intro i
    refine lt_of_le_of_lt
      ((Y j).level_ratio_bound (δ j) (est j) (sch.pos j) (base j) large i) ?_
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (sch.pos j).le) enough
    linarith [(Y j).env_unit (δ j) small i]
  · have raw := (sch.size_limit est).sqrt
    rw [sqrt_zero] at raw
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds raw ?_ ?_
    · refine Eventually.of_forall ?_
      rintro ⟨j,i⟩
      have lognn := log_nonneg (by linarith [(Y j).time_large i] : 1 ≤ 2+(Y j).T i)
      exact div_nonneg (add_nonneg (add_nonneg lognn ((Y j).wnn i)) ((Y j).h_nn i))
        (Nat.cast_nonneg _)
    · refine Eventually.of_forall ?_
      rintro ⟨j,i⟩
      exact (div_le_div_of_nonneg_right ((Y j).log_expense i) (Nat.cast_nonneg _)).trans
        ((Y j).expense_bound (δ j) (est j) (sch.pos j) i)

end HaefligerThurston.Bootstrap
