import FiniteCritical.PackScale

/-!
# Disjoint geometric series in finite differentiability

Absolute summability permits differentiation of the series, also at limit
points of the supports. Disjointness removes the geometric-sum loss in the
uniform bound on every derivative, including order zero.
-/

noncomputable section
namespace Critical.Pack
open Set Metric
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {r k i : ℕ} {q C : ℝ} {D : ℕ → Set E}
    {v : ℕ → E → F} {u : ℕ → E → E}

/-- No regularity of the parameter set is needed for these value identities. -/
def VanishesOutside (D : ℕ → Set E) (v : ℕ → E → F) : Prop :=
  ∀ i x, x ∉ D i → v i x = 0

def series (v : ℕ → E → F) (x : E) := ∑' i, v i x

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem series_on (hD : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hv : VanishesOutside D v) {x : E} (hx : x ∈ D i) :
    series v x = v i x := by
  apply tsum_eq_single i
  intro j hj
  exact hv j x (fun h => Set.disjoint_left.mp (hD hj) h hx)

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem series_off (hv : VanishesOutside D v) {x : E} (hx : x ∉ ⋃ i, D i) :
    series v x = 0 := by
  have h (i : ℕ) : v i x = 0 := hv i x (fun h => hx (Set.mem_iUnion.mpr ⟨i,h⟩))
  simp [series, h]

theorem VanishesOutside.jet (hv : VanishesOutside D u) (hD : ∀ j, IsClosed (D j)) (k : ℕ) :
    VanishesOutside D (fun j => iteratedFDeriv ℝ k (u j)) := by
  intro j x hx
  by_contra h
  apply hx
  have hs : Function.support (u j) ⊆ D j := by
    intro y hy
    exact Classical.byContradiction fun he => hy (hv j y he)
  have h' : x ∈ Function.support (iteratedFDeriv ℝ k (u j)) := h
  exact closure_minimal hs (hD j) (support_iteratedFDeriv_subset k h')

variable [CompleteSpace E]

theorem series_contDiff (hq : 0 ≤ q) (hq' : q < 1)
    (hc : ∀ j, ContDiff ℝ r (u j)) (hb : ∀ j, Size r (C * q^j) (u j)) :
    ContDiff ℝ r (series u) := by
  exact contDiff_tsum (N := (r : ℕ∞)) (v := fun _ j => C * q^j)
    hc (fun _ _ => (summable_geometric_of_lt_one hq hq').mul_left C)
    (fun k j x hk => hb j k (by exact_mod_cast hk) x)

theorem series_jet (hq : 0 ≤ q) (hq' : q < 1)
    (hc : ∀ j, ContDiff ℝ r (u j)) (hb : ∀ j, Size r (C * q^j) (u j))
    (hk : k ≤ r) (x : E) :
    iteratedFDeriv ℝ k (series u) x = series (fun j => iteratedFDeriv ℝ k (u j)) x := by
  exact iteratedFDeriv_tsum_apply (N := (r : ℕ∞)) (v := fun _ j => C * q^j)
    hc (fun _ _ => (summable_geometric_of_lt_one hq hq').mul_left C)
    (fun m j y hm => hb j m (by exact_mod_cast hm) y) (by exact_mod_cast hk) x

theorem series_size (hq : 0 ≤ q) (hq' : q < 1) (hC : 0 ≤ C)
    (hc : ∀ j, ContDiff ℝ r (u j)) (hb : ∀ j, Size r (C * q^j) (u j))
    (hD : Pairwise (fun i j => Disjoint (D i) (D j))) (hd : ∀ j, IsClosed (D j))
    (hu : VanishesOutside D u) : Size r C (series u) := by
  intro k hk x
  rw [series_jet hq hq' hc hb hk]
  by_cases h : x ∈ ⋃ j, D j
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    rw [series_on hD (hu.jet hd k) hi]
    exact (hb i k hk x).trans (mul_le_of_le_one_right hC (pow_le_one₀ hq hq'.le))
  · rw [series_off (hu.jet hd k) h,norm_zero]
    exact hC

/-- A uniform finite-truncation error, at all orders through r. -/
theorem truncation_error (hq : 0 ≤ q) (hq' : q < 1) (hC : 0 ≤ C)
    (hc : ∀ j, ContDiff ℝ r (u j)) (hb : ∀ j, Size r (C * q^j) (u j))
    (hD : Pairwise (fun i j => Disjoint (D i) (D j))) (hd : ∀ j, IsClosed (D j))
    (hu : VanishesOutside D u) (m : ℕ) :
    Size r (C * q^m) (series u - ∑ j ∈ Finset.range m, u j) := by
  let t (j : ℕ) := u (j+m)
  have he : series u - ∑ j ∈ Finset.range m, u j = series t := by
    funext x
    have hs : Summable (fun j => u j x) := by
      apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hq hq').mul_left C)
      intro j
      simpa only [norm_iteratedFDeriv_zero] using hb j 0 (Nat.zero_le _) x
    rw [Pi.sub_apply, Finset.sum_apply, sub_eq_iff_eq_add', series, series]
    exact (hs.sum_add_tsum_nat_add m).symm
  rw [he]
  refine series_size (D:=fun j => D (j+m)) hq hq' (by positivity)
    (fun j => hc (j+m)) ?_ ?_ (fun j => hd (j+m)) (fun j => hu (j+m))
  · intro j
    rw [mul_assoc, ← pow_add, Nat.add_comm m j]
    exact hb (j+m)
  · intro i j hij
    exact hD (fun e => hij (Nat.add_right_cancel e))

end Critical.Pack
