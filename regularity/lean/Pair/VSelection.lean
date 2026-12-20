import Pair.VAverage
import Pair.VBound
import Pair.VDomain
import Pair.VHigh
import Pair.VLimit
import Pair.VTotal

/-! # A single averaged column for all weighted row relations -/
noncomputable section
namespace HTPair.V
open MeasureTheory
open HTOrbit.V (Space Rows Trunc trunc tiny_budget)
open scoped ENNReal

variable {G J Y Z : Type} [Group G] [Countable G] [Countable J]
    [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {σ : Measure Z}
    [IsProbabilityMeasure σ] {s : Space G} {K : J → s.X → G → ℝ}
    {E : J → Set s.X}

/-- Use one measurable subset of the fiber for all words. Each row is
bounded there by its own constant. -/
theorem finish (h : Rows s K) (f : Fiber s ν σ) (b : Trunc s K Set.univ E)
    (hE : ∀ j, MeasurableSet (E j)) (C : Set (Y × Z)) (hC : MeasurableSet C)
    (y : Y) (hgood : ∀ᵐ z ∂σ, (y,z) ∈ C) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hdiag : ∀ m, (∫⁻ z, b.loss (φ m) (f.point (y,z)) ∂σ) ≤ ENNReal.ofReal (1/4))
    (hc : ∀ j, ∃ c : ℝ, ∀ m, (∫⁻ z, h.lowCost j (E j) (b.P (φ m)) (f.point (y,z)) ∂σ)
      ≤ ENNReal.ofReal c) :
    ∃ W, Selected f K C y W := by
  let A := {z : Z | (y,z) ∈ C}
  have hA : MeasurableSet A := (measurable_const.prodMk measurable_id) hC
  obtain ⟨D, hD, hDC, hsize, hrows⟩ :=
    bounded_domain A hA hgood (fun ju : J × G => rowNorm f h y ju.1 ju.2)
      (fun _ => rowNorm_meas f h y _ _)
  have hd : RowBound f h y D := fun j u => hrows (j,u)
  refine limit_selected f K C y (fun m => total f h b y D (φ m))
    (fun m => lowTotal f h b y D (φ m)) ?_ ?_ ?_
  · exact fun m => total_linear f h b y D C hD hsize hd (fun _ hz => hDC hz) _ (hdiag m)
  · exact fun j u => (high_vanish f h b y D hD hd hE j u).comp hφ.tendsto_atTop
  · intro j
    obtain ⟨c, hcost⟩ := hc j
    exact low_fiber_bound f h b y D hD hd hE φ j c hcost

/-- Countably many scalar row families can be averaged at one point
of any positive-measure base set while preserving their linear identities. -/
theorem selection (G J : Type) [Group G] [Countable G] [Countable J] :
    Selection G J := by
  intro s K h Y Z _ _ ν σ _ _ f B hB h0 C hC hc
  let ε : ℝ := 1/4
  have he : 0 < ε := by norm_num [ε]
  have ha : 0 < ENNReal.ofReal (ε / 8) * ν B :=
    ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (by linarith), h0⟩
  obtain ⟨t, ht, hsum⟩ := tiny_budget J _ ha
  choose E hE hsize w hw hbound using fun j => h.low j (t j) (ht j)
  let b := trunc s K h MeasurableSet.univ E hE
  have loss (m : ℕ) : (∫⁻ x, b.loss m x ∂s.μ) ≤ ENNReal.ofReal (ε / 4) * ν B := by
    have hn : (∑' j, s.μ (E j)) ≤ ENNReal.ofReal (ε / 8) * ν B :=
      (ENNReal.tsum_le_tsum hsize).trans hsum
    refine (b.loss_bound hE m).trans ?_
    rw [two_mul]
    refine (add_le_add hn hn).trans_eq ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith),
      show ε / 8 + ε / 8 = ε / 4 by linarith]
  let D (j : J) (m : ℕ) := h.lowCost j (E j) (b.P m)
  have hD (j : J) (m : ℕ) : Measurable (D j m) :=
    h.lowCost_meas j _ (hE j) (b.P_square m)
  have bd (j : J) : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ m, (∫⁻ x, D j m x ∂s.μ) ≤ C :=
    ⟨_, (hw j).lintegral_lt_top, fun m =>
      h.lowCost_bound j _ (hE j) _ (hbound j) (b.P_square m) (b.P_norm m)⟩
  obtain ⟨y, hy, hgood, φ, hφ, hd, hcost⟩ :=
    select_anchor f B hB h0 C hC hc b.loss D b.loss_meas hD loss bd
  exact ⟨y, hy, finish h f b hE C hC y hgood φ hφ hd hcost⟩

end HTPair.V
