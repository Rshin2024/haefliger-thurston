import Pair.VFinite
import Pair.VSchwarz
import Pair.VMeas

/-! # A uniform finite square bound for the low part of each averaged column -/
noncomputable section
namespace HTPair.V
open HTOrbit.V MeasureTheory
open scoped ENNReal Classical

variable {G J Y Z : Type} [Group G] [Countable G] [Countable J]
    [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {σ : Measure Z}
    [IsProbabilityMeasure σ]
    {s : Space G} {K : J → s.X → G → ℝ} {E : J → Set s.X}
    (f : Fiber s ν σ) (h : Rows s K) (b : Trunc s K Set.univ E)

omit [Countable J] [IsProbabilityMeasure σ] in
private theorem low_bound (y : Y) (D : Set Z) (hd : RowBound f h y D)
    (m : ℕ) (j : J) (u : G) :
    ∃ c : ℝ, ∀ z ∈ D, |lowReading f h b y m j u z| ≤ c := by
  obtain ⟨c, hc⟩ := hd j u
  refine ⟨max c 0, ?_⟩
  intro z hz
  unfold lowReading
  split
  · rw [abs_zero]
    exact le_max_right _ _
  · exact (reading_bound f h b y m j u z).trans ((hc z hz).trans (le_max_left ..))

theorem low_fiber_bound (y : Y) (D : Set Z) (hD : MeasurableSet D)
    (hd : RowBound f h y D) (hE : ∀ j, MeasurableSet (E j))
    (φ : ℕ → ℕ) (j : J) (c : ℝ)
    (hc : ∀ m, (∫⁻ z, h.lowCost j (E j) (b.P (φ m)) (f.point (y,z)) ∂σ)
          ≤ ENNReal.ofReal c) :
    ∃ C : ℝ, ∀ m, ∀ F : Finset G,
      (∀ a ∈ F, ∀ u ∈ F, f.tie y a u → a = u) →
      (∑ u ∈ F, (lowTotal f h b y D (φ m) j u)^2) ≤ C := by
  obtain ⟨L, hL, hu⟩ := f.bound
  refine ⟨L * max c 0, ?_⟩
  intro m F hF
  let A (u : G) (z : Z) := ENNReal.ofReal ((lowReading f h b y (φ m) j u z)^2)
  have hA (u : G) : Measurable (A u) :=
    ((lowReading_meas f h b y (φ m) j u (hE j)).pow_const 2).ennreal_ofReal
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL.le (le_max_right c 0))).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), ENNReal.ofReal_mul hL.le]
  calc
    _ ≤ ∑ u ∈ F, ENNReal.ofReal L * (∫⁻ z, A u z ∂σ) := by
      apply Finset.sum_le_sum
      intro u _
      exact schwarz D hD (f.weight u y) (lowReading f h b y (φ m) j u)
        (f.weight_meas u y) (f.weight_sq u y)
        (lowReading_meas f h b y (φ m) j u (hE j))
        (low_bound f h b y D hd (φ m) j u) hL (hu u y)
    _ = ENNReal.ofReal L * (∫⁻ z, ∑ u ∈ F, A u z ∂σ) := by
      rw [← Finset.mul_sum, lintegral_finsetSum F (f := A) (fun u _ => hA u)]
    _ ≤ _ := by
      apply mul_le_mul_right
      exact (lintegral_mono fun z => finite_low f h b y (φ m) j z F hF).trans
        ((hc m).trans (ENNReal.ofReal_le_ofReal (le_max_left ..)))

end HTPair.V
