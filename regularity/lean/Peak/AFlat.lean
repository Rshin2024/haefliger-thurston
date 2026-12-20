import Peak.ADot
import Peak.AInput
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! A flat tensor signal pairs to zero with every weighted weak test. -/
noncomputable section
namespace Peak.A
open Filter Metric MeasureTheory
open scoped Topology

variable {d : Shape}

theorem flat_err {U : Probe d} (hu : err U) : flat U := by
  refine ⟨fun _ => 0, continuous_const, ?_⟩
  change err (U - 0)
  rwa [sub_zero]

/-- Infimum of cones gives a bounded global Lipschitz approximation. -/
private lemma approx_lip {a : Scalar d} {A ε : ℝ} (ha : UniformContinuous a)
    (hA : 1 ≤ A) (hb : ∀ y, |a y| ≤ A) (hε : 0 < ε) :
    ∃ b : Scalar d, lip (fun _ => b) ∧ ∀ z, |a z - b z| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp ha ε hε
  let L := 2 * A / δ
  have hL : 0 ≤ L := div_nonneg (by linarith) hδ.le
  let cone (z y : E d) := a y + L * dist z y
  let b : Scalar d := fun z => ⨅ y, cone z y
  have lo (z y : E d) : -A ≤ cone z y :=
    (abs_le.mp (hb y)).1.trans (le_add_of_nonneg_right (mul_nonneg hL dist_nonneg))
  have bd (z : E d) : BddBelow (Set.range (cone z)) := by
    refine ⟨-A, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact lo z y
  have top (z : E d) : b z ≤ a z := by
    simpa [cone] using (ciInf_le (bd z) z)
  have diff (z t : E d) : b z - b t ≤ L * dist z t := by
    rw [sub_le_comm]
    apply le_ciInf
    intro y
    have hz : b z ≤ cone z y := ciInf_le (bd z) y
    have ht := mul_le_mul_of_nonneg_left (dist_triangle z t y) hL
    unfold cone at hz ⊢
    linarith
  refine ⟨b, ⟨max A L, hA.trans (le_max_left ..), ?_, ?_⟩, ?_⟩
  · intro n z
    refine (abs_le.mpr ⟨le_ciInf (lo z), (top z).trans (abs_le.mp (hb z)).2⟩).trans
      (le_max_left ..)
  · intro n z t
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right A L) dist_nonneg)
    apply abs_le.mpr
    have hd := diff t z
    rw [dist_comm t z] at hd
    exact ⟨by linarith, diff z t⟩
  · intro z
    rw [abs_of_nonneg (sub_nonneg.mpr (top z)), sub_le_comm]
    apply le_ciInf
    intro y
    unfold cone
    by_cases e : dist z y < δ
    · have hd := h e
      rw [Real.dist_eq] at hd
      linarith [le_abs_self (a z - a y), mul_nonneg hL (dist_nonneg (x := z) (y := y))]
    · have hl := mul_le_mul_of_nonneg_left (le_of_not_gt e) hL
      have heq : L * δ = 2 * A := div_mul_cancel₀ _ hδ.ne'
      linarith [(abs_le.mp (hb z)).2, (abs_le.mp (hb y)).1]

private lemma approx_flat {U : Probe d} (hu : good U) (hf : flat U)
    (j : Ind d) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Scalar d, lip (fun _ => b) ∧
      ∀ᶠ n in atTop, ∀ z, |comp U j n z - b z| ≤ 3 * ε := by
  obtain ⟨a, _, ha⟩ := hf
  have h : ∀ᶠ n in atTop, ∀ z, |comp U j n z - a z j| ≤ ε := by
    refine (ha ε hε).mono fun n hn z => ?_
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (U n z - a z) j).trans (hn z)
  obtain ⟨m, hm⟩ := h.exists
  obtain ⟨hc, A, hA, hb, hs⟩ := hu.comp j
  have hk : HasCompactSupport (comp U j m) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E d) A) fun z hz => hs m z ?_
    rw [mem_closedBall_zero_iff] at hz
    exact lt_of_not_ge hz
  obtain ⟨b, bl, e⟩ := approx_lip (hk.uniformContinuous_of_continuous (hc m)) hA (hb m) hε
  refine ⟨b, bl, h.mono fun n hn z => ?_⟩
  have e₁ := abs_le.mp (hn z)
  have e₂ := abs_le.mp (hm z)
  have e₃ := abs_le.mp (e z)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sdot_weak {u : Weight d} (hu : signal u)
    (hweak : ∀ w : Weight d, lip w → Tendsto (fun n => ∫ z, w n z * u n z) atTop (𝓝 0))
    {U : Probe d} (hU : good U) (hf : flat U) (j : Ind d) :
    sdot (comp U j) u = 0 := by
  obtain ⟨C, _, hbu, hsu⟩ := hu.2
  let F : Scalar d := (closedBall (0 : E d) C).indicator (fun _ => C)
  have hF : Integrable F := by
    unfold F
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (isCompact_closedBall (0 : E d) C).measure_lt_top.ne
  have hbound (n : ℕ) (z : E d) : |u n z| ≤ F z := by
    by_cases hz : z ∈ closedBall (0 : E d) C
    · rw [show F z = C from Set.indicator_of_mem hz _]
      exact hbu n z
    · rw [show F z = 0 from Set.indicator_of_notMem hz _]
      rw [mem_closedBall_zero_iff] at hz
      rw [hsu n z (lt_of_not_ge hz), abs_zero]
  have bound (ε : ℝ) (hε : 0 < ε) :
      ‖sdot (comp U j) u‖ ≤ 3 * ε * ∫ z, F z := by
    obtain ⟨b, hb, hclose⟩ := approx_flat hU hf j hε
    have hlim := ((sdot_lim (hU.comp j) hu).sub
      ((hweak _ hb).mono_left Nat.hyperfilter_le_atTop)).norm
    rw [sub_zero] at hlim
    apply le_of_tendsto hlim
    refine (hclose.filter_mono Nat.hyperfilter_le_atTop).mono fun n hn => ?_
    have hi : Integrable (fun z => b z * u n z) := by
      apply ((hb.continuous n).mul (hu.1 n)).integrable_of_hasCompactSupport
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E d) C) fun z hz => ?_
      rw [mem_closedBall_zero_iff] at hz
      exact (show b z * u n z = 0 by rw [hsu n z (lt_of_not_ge hz), mul_zero])
    rw [← integral_sub (prod_integrable (hU.comp j) hu n) hi, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hF.const_mul (3 * ε))
    refine Eventually.of_forall fun z => ?_
    change ‖comp U j n z * u n z - b z * u n z‖ ≤ 3 * ε * F z
    rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hn _) (hbound n z) (abs_nonneg _) (by positivity)
  have he : Tendsto (fun ε : ℝ => 3 * ε * ∫ z, F z) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (h0.const_mul (3:ℝ)).mul_const (∫ z, F z)
  exact norm_le_zero_iff.mp (ge_of_tendsto he (eventually_mem_nhdsWithin.mono bound))

/-- Flat tensor signals vanish against probes that are weakly null componentwise. -/
theorem tdot_flat {U V : Probe d} (hu : good U) (hv : good V) (hf : flat U)
    (hw : ∀ w j, lip w → Tendsto (fun n => ∫ x, w n x * V n x j) atTop (𝓝 0)) :
    tdot U V = 0 := by
  rw [tdot_sum hu hv]
  exact Finset.sum_eq_zero fun j _ => sdot_weak (hv.comp j) (fun w => hw w j) hu hf j

private lemma tensor_bound {x y : Tensor d} {C : ℝ} (hx : ‖x‖ ≤ C) :
    ‖dot x y‖ ≤ Fintype.card (Ind d) * C * ‖y‖ := by
  unfold dot
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Ind d, C * ‖y‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul ((norm_le_pi_norm x j).trans hx) (norm_le_pi_norm y j)
        (norm_nonneg _) ((norm_nonneg _).trans hx)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

private lemma probe_norm_integrable {V : Probe d} (hv : good V) (n : ℕ) :
    Integrable (fun y => ‖V n y‖) := by
  obtain ⟨C, _, _, hs⟩ := hv.2
  apply (hv.1 n).norm.integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E d) C) fun y hy => ?_
  rw [mem_closedBall_zero_iff] at hy
  change ‖V n y‖ = 0
  rw [hs n y (lt_of_not_ge hy), norm_zero]

/-- One constant for the left signal bounds all pairings by the first moment
of the right signal. -/
theorem tdot_first {U : Probe d} (hu : good U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {V : Probe d} {x : ℕ → ℝ} {a : ℝ}, good V →
      Asym (fun n => ∫ y, ‖V n y‖) x → Tendsto x uf (𝓝 a) → |tdot U V| ≤ K * a := by
  obtain ⟨C, hC, hb, _⟩ := hu.2
  let K : ℝ := Fintype.card (Ind d) * C
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hC)
  refine ⟨K, hK, ?_⟩
  intro V x a hv ha hx
  have hl : Tendsto (fun ε : ℝ => K * (a + ε)) (𝓝[>] 0) (𝓝 (K * a)) := by
    have h0 : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (h0.const_add a).const_mul K
  apply ge_of_tendsto hl
  refine eventually_mem_nhdsWithin.mono fun ε hε => ?_
  refine le_of_tendsto_of_tendsto (tdot_lim hu hv).abs ((hx.add_const ε).const_mul K) ?_
  refine ((ha ε hε).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn hK)
  change |test U V 1 n| ≤ K * ∫ y, ‖V n y‖
  unfold test
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((probe_norm_integrable hv n).const_mul K)
  refine Eventually.of_forall fun y => ?_
  change ‖(1 : ℝ) * dot (U n y) (V n y)‖ ≤ K * ‖V n y‖
  rw [one_mul]
  exact tensor_bound (hb n y)

end Peak.A
