import BootstrapLimit

/-!
# Arrays of input cycles

Each row is one tower. The initial order can vary from row to row. These
arguments control exceptional sets in ℕ × ℕ, not just diagonal sequences.
The ratio δ is T₀ divided by the prescribed first compression level.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace HaefligerThurston.Bootstrap

/-- Rowwise convergence together with uniform estimates on all late rows
gives convergence off a finite set of pairs. -/
lemma eventually_pairs {P : ℕ → ℕ → Prop}
    (rows : ∀ j, ∀ᶠ i in atTop, P j i) (late : ∀ᶠ j in atTop, ∀ i, P j i) :
    ∀ᶠ z : ℕ × ℕ in cofinite, P z.1 z.2 := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp late
  have bad (j : ℕ) : {i | ¬ P j i}.Finite := by
    apply eventually_cofinite.mp
    rw [Nat.cofinite_eq_atTop]
    exact rows j
  have finiteBad := (Set.finite_Iio n).biUnion
    (fun j _ => (bad j).image (fun i => (j,i)))
  refine eventually_cofinite.mpr (finiteBad.subset ?_)
  rintro ⟨j,i⟩ h
  change ¬P j i at h
  have hj : j ∈ Set.Iio n := lt_of_not_ge fun le => h (hn j le i)
  exact Set.mem_iUnion₂.mpr ⟨j,hj,i,h,rfl⟩

lemma limit_pairs {u : ℕ → ℕ → ℝ} (nn : ∀ j i, 0 ≤ u j i)
    (rows : ∀ j, Tendsto (u j) atTop (𝓝 0))
    (late : ∀ b, 0 < b → ∀ᶠ j in atTop, ∀ i, u j i < b) :
    Tendsto (fun z : ℕ × ℕ => u z.1 z.2) cofinite (𝓝 0) :=
  tendsto_order.mpr ⟨fun _ hb => Eventually.of_forall fun z =>
    hb.trans_le (nn z.1 z.2), fun b hb => eventually_pairs
      (P := fun j i => u j i < b) (fun j => (tendsto_order.mp (rows j)).2 b hb)
      (late b hb)⟩

namespace Tower

variable {p : Parameters} (X : Tower p)

/-- A normalized size that also accounts for log(2+T). -/
def clock (i : ℕ) := (1 + log (X.T i)) / X.T i
def size (i : ℕ) := X.clock i + X.w i / X.T i + X.h i / X.T i

lemma clock_pos (i : ℕ) : 0 < X.clock i := by
  have h := log_nonneg (by linarith [X.time_large i] : 1 ≤ X.T i)
  exact div_pos (by linarith) (X.time_pos i)

lemma clock_covers (i : ℕ) : log (2 + X.T i) / X.T i ≤ X.clock i := by
  have h : 2 + X.T i ≤ 2 * X.T i := by linarith [X.time_large i]
  have l := log_le_log (by linarith [X.time_large i] : 0 < 2 + X.T i) h
  rw [log_mul (by norm_num) (X.time_pos i).ne'] at l
  exact div_le_div_of_nonneg_right
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]) (X.time_pos i).le

lemma clock_bound (i : ℕ) : X.clock i ≤ X.clock 0 := by
  have h := log_le_sub_one_of_pos (div_pos (X.time_pos i) (X.time_pos 0))
  rw [log_div (X.time_pos i).ne' (X.time_pos 0).ne'] at h
  have h' := mul_le_mul_of_nonneg_right h (X.time_pos 0).le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ (X.time_pos 0).ne'] at h'
  have low := log_nonneg (by linarith [X.large] : 1 ≤ X.T 0)
  unfold clock
  rw [div_le_div_iff₀ (X.time_pos i) (X.time_pos 0)]
  linarith [mul_le_mul_of_nonneg_left (X.time_mono (Nat.zero_le i)) low]

lemma size_nn (i : ℕ) : 0 ≤ X.size i :=
  add_nonneg (add_nonneg (X.clock_pos i).le
    (div_nonneg (X.wnn i) (X.time_pos i).le))
    (div_nonneg (X.h_nn i) (X.time_pos i).le)

lemma size_small (localEst : X.LocalBounds) : Tendsto X.size atTop (𝓝 0) := by
  have hl : Tendsto (fun i => log (X.T i) / X.T i) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp X.time_unbounded
  have lim := (((X.time_unbounded.const_div_atTop 1).add hl).add
    (X.width_small localEst)).add (X.radius_small localEst)
  change Tendsto (fun i => X.size i) atTop (𝓝 0)
  simpa [size, clock, add_div] using lim

/-- A fixed starting order gives a bound on the whole row. -/
def hCap (q : ℕ) : ℝ := p.D / ↑(q-p.s) + p.cost / X.T 0

lemma h_uniform (localEst : X.LocalBounds) {q : ℕ} (good : X.Good 0 q)
    (cheap : (q : ℝ)*p.cost ≤ X.T 0) (i : ℕ) :
    X.h i / X.T i ≤ X.hCap q := by
  have g := X.preserve_initial localEst good cheap i
  refine (X.h_ratio good.2.1 (X.order_ge g)).trans ?_
  exact add_le_add_right (div_le_div_of_nonneg_left p.cost_nn (X.time_pos 0)
    (X.time_mono (Nat.zero_le i))) _

def wCap (q : ℕ) : ℝ :=
  X.w 0 / X.T 0 + (p.A / (p.κ-p.d)) * (1 / X.T 0 + X.hCap q)

lemma w_uniform (localEst : X.LocalBounds) {q : ℕ} (good : X.Good 0 q)
    (cheap : (q : ℝ)*p.cost ≤ X.T 0) (i : ℕ) :
    X.w i / X.T i ≤ X.wCap q := by
  let b := 1 / X.T 0 + X.hCap q
  have hd := sub_pos.mpr p.dlt
  have hn : 0 ≤ X.hCap q :=
    le_trans (div_nonneg (X.h_nn 0) (X.time_pos 0).le) (X.h_uniform localEst good cheap 0)
  have hb : 0 ≤ b := add_nonneg (div_nonneg zero_le_one (X.time_pos 0).le) hn
  have hw : p.d*X.wCap q + p.A*b ≤ p.κ*X.wCap q := by
    have h0 := mul_nonneg hd.le (div_nonneg (X.wnn 0) (X.time_pos 0).le)
    have eq : (p.κ-p.d)*(p.A/(p.κ-p.d)) = p.A := by field_simp
    change p.d * (X.w 0 / X.T 0 + p.A/(p.κ-p.d)*b) + p.A*b ≤
      p.κ * (X.w 0 / X.T 0 + p.A/(p.κ-p.d)*b)
    linarith [congrArg (fun t => t*b) eq]
  induction i with
  | zero =>
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg p.Ann hd.le) hb)
  | succ i ih =>
    have force : 1 + X.h i ≤ b * X.T i := by
      rw [← div_le_iff₀ (X.time_pos i), add_div]
      exact add_le_add (div_le_div_of_nonneg_left zero_le_one (X.time_pos 0)
        (X.time_mono (Nat.zero_le i))) (X.h_uniform localEst good cheap i)
    rw [div_le_iff₀ (X.time_pos i)] at ih
    rw [div_le_iff₀ (X.time_pos (i+1)), X.geometric]
    refine (localEst.count i (X.all_ready localEst i)).trans ?_
    linarith [mul_le_mul_of_nonneg_left ih p.dnn,
      mul_le_mul_of_nonneg_left force p.Ann, mul_le_mul_of_nonneg_right hw (X.time_pos i).le]

end Tower

variable {p : Parameters} (Y : ℕ → Tower p)

/-- Each fixed order becomes good off a finite set of pairs if good at the
start of all sufficiently late rows. -/
theorem array_order (est : ∀ j, (Y j).LocalBounds) {r : ℕ} (hr : p.r₀ ≤ r)
    (init : ∀ᶠ j in atTop, (Y j).Good 0 r ∧ (r : ℝ)*p.cost ≤ (Y j).T 0) :
    ∀ᶠ z : ℕ × ℕ in cofinite, (Y z.1).Good z.2 r := by
  refine eventually_pairs (P := fun j i => (Y j).Good i r)
    (fun j => (Y j).eventually_good (est j) hr) ?_
  filter_upwards [init] with j h
  exact (Y j).preserve_initial (est j) h.1 h.2

/-- The four limits are starting conditions only. No bound on a later row
entry, or supremum over a row, occurs in the hypotheses. -/
structure Schedule (δ : ℕ → ℝ) (q : ℕ → ℕ) : Prop where
  pos : ∀ j, 0 < δ j
  init : ∀ᶠ j in atTop, (Y j).Good 0 (q j) ∧ (q j : ℝ)*p.cost ≤ (Y j).T 0
  order : Tendsto (fun j => δ j / ↑(q j - p.s)) atTop (𝓝 0)
  initialTime : Tendsto (fun j => δ j / (Y j).T 0) atTop (𝓝 0)
  initialWidth : Tendsto (fun j => δ j * ((Y j).w 0 / (Y j).T 0)) atTop (𝓝 0)
  initialClock : Tendsto (fun j => δ j * (Y j).clock 0) atTop (𝓝 0)

variable {Y} {δ : ℕ → ℝ} {q : ℕ → ℕ}

lemma Schedule.uniform_size (sch : Schedule Y δ q) (est : ∀ j, (Y j).LocalBounds)
    (b : ℝ) (hb : 0 < b) :
    ∀ᶠ j in atTop, ∀ i, δ j * (Y j).size i < b := by
  have h : Tendsto (fun j => δ j * (Y j).hCap (q j)) atTop (𝓝 0) := by
    have lim := (sch.order.const_mul p.D).add (sch.initialTime.const_mul p.cost)
    rw [mul_zero, mul_zero, add_zero] at lim
    refine lim.congr fun j => ?_
    unfold Tower.hCap
    ring
  have w : Tendsto (fun j => δ j * (Y j).wCap (q j)) atTop (𝓝 0) := by
    have lim := sch.initialWidth.add ((sch.initialTime.add h).const_mul (p.A/(p.κ-p.d)))
    simp only [zero_add,mul_zero] at lim
    refine lim.congr fun j => ?_
    unfold Tower.wCap
    ring
  have lim := (sch.initialClock.add w).add h
  simp only [zero_add] at lim
  filter_upwards [sch.init, (tendsto_order.mp lim).2 b hb] with j hq hj
  intro i
  have bd := add_le_add (add_le_add ((Y j).clock_bound i)
    ((Y j).w_uniform (est j) hq.1 hq.2 i)) ((Y j).h_uniform (est j) hq.1 hq.2 i)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left bd (sch.pos j).le)
    (by rw [mul_add, mul_add]; exact hj)

/-- The little-o estimate needed for simultaneous compression. -/
theorem Schedule.size_limit (sch : Schedule Y δ q) (est : ∀ j, (Y j).LocalBounds) :
    Tendsto (fun z : ℕ × ℕ => δ z.1 * (Y z.1).size z.2) cofinite (𝓝 0) := by
  refine limit_pairs (u := fun j i => δ j * (Y j).size i)
    (fun j i => mul_nonneg (sch.pos j).le ((Y j).size_nn i)) ?_ (sch.uniform_size est)
  intro j
  simpa using ((Y j).size_small (est j)).const_mul (δ j)

end HaefligerThurston.Bootstrap
