import Orbit.CJacSmall
import Orbit.MxBand
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Uniform control of the derivative discrepancy on the near part of each band. -/
noncomputable section
namespace HTOrbit.Mx
open Metric MeasureTheory Filter
open scoped Topology ContDiff

variable {d : Shape}

/-- All dyadic bands eventually see only distances smaller than a fixed tolerance. -/
private lemma band_scale {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n : ℝ) + 1 ≤ band n k * t := by
  have hw : Tendsto wh atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hw.eventually (eventually_ge_atTop (1/t))] with n hn
  intro k
  have h₁ : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have h₂ : (n : ℝ) + 1 ≤ wh n := by
    unfold wh
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
  have hf : wh n ^ 10 ≤ band n k :=
    le_mul_of_one_le_right (by unfold wh; positivity)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  calc
    _ ≤ wh n := h₂
    _ ≤ wh n * (wh n * t) := le_mul_of_one_le_right (zero_le_one.trans h₁)
      ((div_le_iff₀ ht).mp hn)
    _ = wh n ^ 2 * t := by rw [sq, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ h₁ (by decide : 2 ≤ 10)).trans hf) ht.le

private lemma near_off {n k : ℕ} {t : ℝ} {x y : E d}
    (hn : (n : ℝ) + 1 ≤ band n k * t) (h : t < dist x y) : near n k x y = 0 := by
  have hp : 0 ≤ band n k := by unfold band wh; positivity
  exact max_eq_left (sub_nonpos.mpr ((one_le_div (by positivity : 0 < (n : ℝ) + 1)).mpr
    (hn.trans (mul_le_mul_of_nonneg_left h.le hp))))

private lemma jac_integral_bound {C t : ℝ} {g h : D d} (hg : ctrl C g) (hh : ctrl C h)
    {n k : ℕ} (hs : (n : ℝ) + 1 ≤ band n k * t) (R : ℝ) :
    (∫ x in closedBall (0 : E d) R, near n k (g x) (h x) *
      ‖fderiv ℝ (g : E d → E d) x - fderiv ℝ (h : E d → E d) x‖) ≤
      ∫ x in {x : E d | dist (g x) (h x) ≤ t},
        ‖fderiv ℝ (g : E d → E d) x - fderiv ℝ (h : E d → E d) x‖ := by
  let F := fun x => ‖fderiv ℝ (g : E d → E d) x - fderiv ℝ (h : E d → E d) x‖
  have h1 : 1 ≤ d.d + 1 := Nat.succ_pos _
  have cg : ContDiff ℝ 1 (g : E d → E d) := hg.1.regular.of_le (by exact_mod_cast h1)
  have ch : ContDiff ℝ 1 (h : E d → E d) := hh.1.regular.of_le (by exact_mod_cast h1)
  have hF : Integrable F volume := by
    have hc : Continuous F :=
      ((cg.continuous_fderiv (by norm_num)).sub (ch.continuous_fderiv (by norm_num))).norm
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall (0 : E d) C)
    intro y hy
    have he : (g : E d → E d) =ᶠ[𝓝 y] (h : E d → E d) :=
      (isClosed_closedBall.isOpen_compl.eventually_mem hy).mono
        (fun z hz => (hg.1.supp z hz).trans (hh.1.supp z hz).symm)
    simp only [F, he.fderiv_eq, sub_self, norm_zero]
  let S := {x : E d | dist (g x) (h x) ≤ t}
  have hS : MeasurableSet S :=
    measurableSet_le (cg.continuous.dist ch.continuous).measurable measurable_const
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator hS]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (hF.indicator hS)
    (ae_of_all _ fun x => ?_)
  · exact Set.indicator_nonneg (fun y _ => mul_nonneg (near_nonneg _ _ _ _) (norm_nonneg _)) x
  · by_cases hx : x ∈ closedBall (0 : E d) R
    · rw [Set.indicator_of_mem hx]
      by_cases hy : x ∈ S
      · rw [Set.indicator_of_mem hy]
        exact mul_le_of_le_one_left (norm_nonneg _) (near_le_one _ _ _ _)
      · rw [Set.indicator_of_notMem hy, near_off hs (lt_of_not_ge hy), zero_mul]
    · rw [Set.indicator_of_notMem hx]
      exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) x

theorem eventually_near_derivative {a b : Maps d} (ha : uniformD a) (hb : uniformD b)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (R ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ k : ℕ,
      (∫ x in closedBall (0 : E d) R, near (N m) k (a m x) (b m x) *
        ‖fderiv ℝ (a m : E d → E d) x - fderiv ℝ (b m : E d → E d) x‖) ≤ ε := by
  obtain ⟨A, hA, h₁⟩ := ha
  obtain ⟨B, _, h₂⟩ := hb
  obtain ⟨t, ht, hsmall⟩ := derivative_small (d := d) (max A B) ε (le_max_of_le_left hA) he
  filter_upwards [hN.eventually (band_scale ht)] with m hm
  intro k
  have hl := le_max_left A B
  have hr := le_max_right A B
  have hg : ctrl (max A B) (a m) := ⟨(h₁ m).1.mono hl hl, (h₁ m).2.mono hl hl⟩
  have hh : ctrl (max A B) (b m) := ⟨(h₂ m).1.mono hr hr, (h₂ m).2.mono hr hr⟩
  exact (jac_integral_bound hg hh (hm k) R).trans (hsmall _ _ hg hh)

/-- Weak convergence of the nonnegative test u times the derivative
discrepancy forces equality of the two matrix marks on ties. -/
theorem tie_derivative {d : Shape} {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {N : ℕ → ℕ} {R : ℝ} {marks : ℕ → ℕ → E d → Y}
    {μ : Measure Y} [IsFiniteMeasure μ] (hN : Tendsto N atTop atTop)
    (hc : ∀ m k, Continuous (marks m k))
    (hw : ∀ W : C(Y,ℝ), Tendsto (fun m => avg fun k : Fin (N m) =>
      ∫ x in closedBall (0 : E d) R, W (marks m k.val x))
      (hyperfilter ℕ).toFilter (𝓝 (∫ y, W y ∂μ)))
    (u : C(Y,ℝ)) (hb : ∀ y, 0 ≤ u y) (A B : Y → Matrix d)
    (hA : Continuous A) (hB : Continuous B) (a b : Maps d)
    (ha : uniformD a) (hb' : uniformD b)
    (he : ∀ m k x, u (marks m k x) = near (N m) k (a m x) (b m x))
    (h1 : ∀ m k x, A (marks m k x) = fderiv ℝ (a m : E d → E d) x)
    (h2 : ∀ m k x, B (marks m k x) = fderiv ℝ (b m : E d → E d) x) :
    ∀ᵐ y ∂μ, u y = 1 → A y = B y := by
  let W : C(Y,ℝ) := ⟨fun y => u y * ‖A y - B y‖, u.continuous.mul (hA.sub hB).norm⟩
  have hW : ∀ y, 0 ≤ W y := fun y => mul_nonneg (hb y) (norm_nonneg _)
  have hi : Integrable W μ := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn W.continuous.continuousOn
    exact (integrable_const C).mono' W.continuous.aestronglyMeasurable
      (ae_of_all _ fun y => hC y (Set.mem_univ y))
  have hz : (∫ y, W y ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hW)
    by_contra! hp
    let δ := (∫ y, W y ∂μ) / 2
    suffices hle : (∫ y, W y ∂μ) ≤ δ from (not_lt_of_ge hle) (half_lt_self hp)
    apply le_of_tendsto (hw W)
    apply Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop
    filter_upwards [hN.eventually (eventually_gt_atTop 0),
      eventually_near_derivative ha hb' hN R δ (half_pos hp)] with m hn hm
    have hn' : 0 < (N m : ℝ) := Nat.cast_pos.mpr hn
    rw [avg, Fintype.card_fin]
    apply (div_le_iff₀ hn').mpr
    calc
      _ ≤ ∑ _k : Fin (N m), δ := by
        refine Finset.sum_le_sum fun k _ => ?_
        let v : C(E d,Y) := ⟨marks m k.val, hc m k.val⟩
        change (∫ x in closedBall (0 : E d) R, W (v x)) ≤ δ
        simp only [v, W, ContinuousMap.coe_mk, he, h1, h2]
        exact hm k.val
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hW hi).mp hz] with y hy
  intro hu
  change u y * ‖A y - B y‖ = 0 at hy
  rwa [hu, one_mul, norm_eq_zero, sub_eq_zero] at hy

end HTOrbit.Mx
