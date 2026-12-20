import RapidInverse
import RapidScale

/-! Rapidity for forward maps suffices, in every dimension. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Assembly Filter Metric Real
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {w : I → ℝ} {x : I → Diff E}

lemma rate_little {a : I → ℝ} (top : Tendsto w cofinite atTop) (h : Rates.Rapid w a)
    {e : ℝ} (he : 0 < e) : ∀ᶠ i in cofinite, a i ≤ e := by
  obtain ⟨c,_,b⟩ := h 1 zero_lt_one
  have hh : Tendsto (fun i => c * exp (-w i)) cofinite (nhds 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp top).const_mul c
  filter_upwards [hh.eventually_le_const he] with i hi
  exact (b i).trans (by simpa using hi)

lemma rate_of_eventual {a b : I → ℝ} (h : Rates.Rapid w b)
    (e : ∀ᶠ i in cofinite, a i ≤ b i) : Rates.Rapid w a := by
  intro M hm
  obtain ⟨c,hc,k⟩ := h M hm
  apply Rates.eventual hc
  filter_upwards [e] with i hi
  exact hi.trans (k i)

theorem Decays.both (h : Decays w x) (top : Tendsto w cofinite atTop) : Both w x := by
  refine ⟨h,gauge_sub.mpr ?_⟩
  intro n
  induction n with
  | zero =>
    exact (gauge_sub.mp h 0).smaller (fun i => inverse_zero (x i) 0)
  | succ n ih =>
    have hk : 0 ≤ coefficient n := by unfold coefficient; positivity
    have ha := gauge_sub.mp h (n+1)
    have hb := rate_scale hk ha
    have hc := rate_scale (show (0:ℝ) ≤ 2*(1+coefficient n) by positivity) ha
    apply rate_of_eventual hc
    filter_upwards [rate_little top ih zero_lt_one,
      rate_little top hb (show (0:ℝ) < 1/2 by norm_num)] with i hi hj
    have p := inverse_estimate (x i) n hi
    change gauge (x i)⁻¹ (n+1) ≤ 2*(1+coefficient n) * gauge (x i) (n+1)
    change coefficient n * gauge (x i) (n+1) ≤ 1/2 at hj
    linarith [mul_le_mul_of_nonneg_right hj (gauge_nn (x i)⁻¹ (n+1))]

lemma wt_cofinite : Tendsto wt cofinite atTop := by rw [Nat.cofinite_eq_atTop];exact wt_top

lemma Decays.sequence {u : ℕ → Diff E} (h : Decays wt u) {r : ℝ} (b : ∀ i, Inside (u i).val r) :
    Sequences u :=
  ⟨h.both wt_cofinite,r,b⟩

end HaefligerThurston.Rapid
