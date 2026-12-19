import RowRateBootstrap

/-!
# Positive clipped initial scales from arbitrary rapid bounds

The positive summand handles rows on which the supplied seminorm is
zero. The clipping can affect only finitely many initial inequalities.
-/

noncomputable section
namespace HaefligerThurston.RowRate
open HaefligerThurston.Summation HaefligerThurston.Assembly HaefligerThurston.Rapid
open Filter Real
variable {u : ℕ → ℝ} {C c : ℝ} {n : ℕ}


def clipped (a : ℕ → ℝ) (c : ℝ) (n : ℕ) (ν : ℕ) :=
  min c (tol ν + (a ν)^((n:ℝ)⁻¹))

variable {a : ℕ → ℝ}

lemma clipped_cap (a : ℕ → ℝ) (c : ℝ) (n ν : ℕ) : clipped a c n ν ≤ c := min_le_left _ _

lemma clipped_pos (hc : 0 < c) (ha : ∀ ν, 0 ≤ a ν) (n ν : ℕ) : 0 < clipped a c n ν :=
  lt_min hc (add_pos_of_pos_of_nonneg (tol_pos ν) (rpow_nonneg (ha ν) _))

lemma clipped_rapid (h : Rates.Rapid wt a) (ha : ∀ ν, 0 ≤ a ν) (hn : n ≠ 0) (c : ℝ) :
    Rates.Rapid wt (clipped a c n) :=
  (rate_add tol_rapid (rapid_root h ha hn)).smaller (fun _ => min_le_right _ _)

theorem clipped_seed (h : Rates.Rapid wt a) (ha : ∀ ν, 0 ≤ a ν)
    (hc : 0 < c) (hs : c < 1) (hn : n ≠ 0) : Seed (clipped a c n) :=
  ⟨clipped_pos hc ha n,⟨c,hs,clipped_cap _ _ _⟩,clipped_rapid h ha hn _⟩

lemma clipped_valid (ha : ∀ ν, 0 ≤ a ν) (hn : n ≠ 0) {ν : ℕ} (h : a ν ≤ c^n) :
    a ν ≤ clipped a c n ν ^ n := by
  unfold clipped
  rcases le_total c (tol ν + (a ν)^((n:ℝ)⁻¹)) with e|e
  · rwa [min_eq_left e]
  · rw [min_eq_right e]
    exact (rpow_inv_natCast_pow (ha ν) hn).symm.le.trans
      (pow_le_pow_left₀ (rpow_nonneg (ha ν) _) (le_add_of_nonneg_left (tol_pos ν).le) _)

theorem clipped_eventually (h : Rates.Rapid wt a) (ha : ∀ ν, 0 ≤ a ν)
    (hc : 0 < c) (hn : n ≠ 0) : ∀ᶠ ν in atTop, a ν ≤ clipped a c n ν ^ n := by
  filter_upwards [rate_eventual h (pow_pos hc n)] with ν e
  exact clipped_valid ha hn e

theorem generate (h : Rates.Rapid wt a) (ha : ∀ ν, 0 ≤ a ν) (hc : 0 < c) (hn : n ≠ 0) :
    ∃ u, Seed u ∧ (∀ ν, u ν ≤ c) ∧ ∀ᶠ ν in atTop, a ν ≤ u ν ^ n := by
  let d := min c (1/2)
  have hd : 0 < d := lt_min hc (by norm_num)
  have hs : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
  exact ⟨clipped a d n,clipped_seed h ha hd hs hn,
    fun ν => (clipped_cap ..).trans (min_le_left ..),clipped_eventually h ha hd hn⟩

theorem generate32 (h : Rates.Rapid wt a) (ha : ∀ ν, 0 ≤ a ν) (hc : 0 < c) :
    ∃ u, Seed u ∧ (∀ ν, u ν ≤ c) ∧ ∀ᶠ ν in atTop, a ν ≤ u ν ^ 32 :=
  generate h ha hc (by decide)

lemma rapid_finset {I : Type} (s : Finset I) (f : I → ℕ → ℝ)
    (h : ∀ i ∈ s, Rates.Rapid wt (f i)) : Rates.Rapid wt (fun ν => ∑ i ∈ s, f i ν) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero_rate wt
  | @insert x s hx ih =>
    have a := h x (Finset.mem_insert_self ..)
    have b := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert hx]
    exact rate_add a b

end HaefligerThurston.RowRate
