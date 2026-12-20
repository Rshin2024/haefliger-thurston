import Orbit.ARieszDefs
import Orbit.AUnique

/-! Tied labels give the same Gram tests and the same representing coefficients. -/
namespace HTOrbit
open MeasureTheory Filter TopologicalSpace

variable {d : Shape} {G Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} {tie : Y → G → G → Prop} {u : Ultrafilter ℕ}
    {U : G → C(Y, ℝ) → Weight d}

/-- On the support of the tie tag, the two columns have equal Gram tests. -/
theorem A_tag_gram (h : ATest μ tie u U) (a b c : G) (W : C(Y, ℝ)) :
    (∫ y, h.weight c y * h.tag c a y * (h.tag a b * W) y * (h.tag a b * W) y ∂μ) =
    ∫ y, h.weight c y * h.tag c b y * (h.tag a b * W) y * (h.tag a b * W) y ∂μ := by
  apply integral_congr_ae
  filter_upwards [h.equiv, h.tag_eq a b, h.tag_eq c a, h.tag_eq c b] with y he hab hca hcb
  by_cases ht : tie y a b
  · have eq : h.tag c a y = h.tag c b y := by
      by_cases hc : tie y c a
      · exact (hca.1 hc).trans (hcb.1 (he.trans hc ht)).symm
      · exact (hca.2 hc).trans (hcb.2 fun hb => hc (he.trans hb (he.symm ht))).symm
    rw [eq]
  · simp only [ContinuousMap.mul_apply, hab.2 ht, zero_mul, mul_zero]

/-- Uniqueness against continuous tests identifies the coefficients on tied labels. -/
theorem A_row_tied [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [BorelSpace Y] [IsFiniteMeasure μ] (h : ATest μ tie u U) (V : G → Y → ℝ)
    (hv : ∀ a, MemLp (V a) 2 μ)
    (hp : ∀ a b : G, ∀ W : C(Y, ℝ),
      (∫ y, V a y * (h.tag a b * W) y ∂μ) = ∫ y, V b y * (h.tag a b * W) y ∂μ)
    (a b : G) : ∀ᵐ y ∂μ, tie y a b → V a y = V b y := by
  have hm : MemLp (h.tag a b) 2 μ := (h.tag a b).memLp μ ℝ
  have eq : (fun y => V a y * h.tag a b y) =ᵐ[μ] (fun y => V b y * h.tag a b y) := by
    apply A_unique ((hv a).integrable_mul hm) ((hv b).integrable_mul hm)
    intro W
    simpa only [Pi.mul_apply, ContinuousMap.mul_apply, mul_assoc] using hp a b W
  filter_upwards [eq, h.tag_eq a b] with y hy ht
  intro hty
  simpa only [ht.1 hty, mul_one] using hy

end HTOrbit
