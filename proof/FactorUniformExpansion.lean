import FactorOrderStep

/-!
# Uniform high-order fragmented expansion from fixed low estimates

One finite base order is specified by the dimension. The inductive
step controls the auxiliary transports, then the explicit remainder.
At no point does a high-order constant multiply the leading term.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry.Data
open MeasureTheory Set Metric Coordinates
open scoped ContDiff

variable {I : Type*} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  (a : Atlas (Space I)) {B K : Set (Space I)} {r : ℕ} {M J U : ℝ}

theorem all_orders (hB : IsCompact B) (hK : IsCompact K)
    (hM : 1 ≤ M) (hJ : 1 ≤ J) (hU : 0 ≤ U)
    (hr : bottom I ≤ r) : ∃ D : ℝ, 0 ≤ D ∧ AtOrder μ a B K M J U r D := by
  induction r, hr using Nat.le_induction with
  | base =>
    refine ⟨U,hU,?_⟩
    intro δ η ε g b z i
    have hq := z.order_eq μ (show 2 ≤ bottom I by unfold bottom; omega) i
    exact hq.symm.le.trans (z.base i)
  | succ r hr ih =>
    obtain ⟨D,hD,hd⟩ := ih
    obtain ⟨C,hC,hc⟩ := lower_step μ hB hK (r := r+1) (by omega) hM hJ hU hD hd
    let L := auxCost a.m (r+1) M J
    have hL : 0 ≤ L := Real.sqrt_nonneg _
    refine ⟨L*(C+1),by positivity,?_⟩
    intro δ η ε g b z i
    apply (b.auxiliary_bound μ (by unfold bottom at hr; omega : 1 < r+1) z.small
      (zero_le_one.trans hM) (zero_le_one.trans hJ) z.derivative z.jacobian i).trans
    rw [mul_assoc L]
    apply mul_le_mul_of_nonneg_left _ hL
    have hh := (hc b z).trans (mul_le_mul_of_nonneg_left
      (budget_mono μ (by omega : r+1-1 ≤ r+1) g) hC)
    linarith only [hh, (order_le_total μ (le_refl (r+1)) g).trans (total_budget μ _ _)]

theorem lower_all (hB : IsCompact B) (hK : IsCompact K)
    (hM : 1 ≤ M) (hJ : 1 ≤ J) (hU : 0 ≤ U) (hr : bottom I < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ η ε : ℝ} {g : Space I → Space I}
      (b : Data a δ η ε g), Low μ b B K M J U →
      size μ (b.lower r) ≤ C * budget μ (r-1) g := by
  obtain ⟨D,hD,hd⟩ := all_orders μ a hB hK hM hJ hU (by omega : bottom I ≤ r-1)
  exact lower_step μ hB hK hr hM hJ hU hD hd

/-- The leading coefficient is fixed before r. The only analytic
assumptions left here are fixed order bounds through bottom I. -/
theorem uniform_expansion (hB : IsCompact B) (hK : IsCompact K)
    (hM : 1 ≤ M) (hJ : 1 ≤ J) (hU : 0 ≤ U) {K₀ : ℝ} (hk : 0 ≤ K₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, bottom I < r → ∃ D : ℝ, 0 ≤ D ∧
      ∀ {δ η ε : ℝ} {g : Space I → Space I} (b : Data a δ η ε g),
        Low μ b B K M J U → ε ≤ K₀*δ^2 →
        orderNorm μ r (⇑(b.Φ a.m) - id) ≤
          expansion (Module.finrank ℝ (Space I)) r C δ * orderNorm μ r g +
          D * budget μ (r-1) g := by
  obtain ⟨C,hC,h⟩ := dsharp μ a hk
  refine ⟨C,hC,?_⟩
  intro r hr
  obtain ⟨D,hD,hd⟩ := lower_all μ a hB hK hM hJ hU hr
  refine ⟨D,hD,?_⟩
  intro δ η ε g b z he
  exact (h b he z.small r (by unfold bottom at hr; omega)).trans
    (add_le_add le_rfl (hd b z))

end HaefligerThurston.Factor.Geometry.Data
