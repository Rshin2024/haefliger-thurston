import Pair.VMeas

/-! A finite set of distinct tie classes contributes at most the low-column cost. -/
noncomputable section
namespace HTPair.V
open HTOrbit.V MeasureTheory
open scoped ENNReal Classical

variable {G J Y Z : Type} [Group G] [Countable G]
    [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {σ : Measure Z}
    {s : Space G} {K : J → s.X → G → ℝ} {E : J → Set s.X}
    (f : Fiber s ν σ) (h : Rows s K) (b : Trunc s K Set.univ E)

theorem finite_low (y : Y) (m : ℕ) (j : J) (z : Z) (F : Finset G)
    (hF : ∀ a ∈ F, ∀ b ∈ F, f.tie y a b → a = b) :
    (∑ u ∈ F, ENNReal.ofReal ((lowReading f h b y m j u z)^2)) ≤
      h.lowCost j (E j) (b.P m) (f.point (y,z)) := by
  have hi : Set.InjOn (s.rep (f.point (y,z))) (↑F) := by
    intro a ha b hb hab
    exact hF a ha b hb ((f.same y z a b).mp ((s.rep_eq _ a b).mp hab))
  unfold Rows.lowCost
  refine le_trans ?_ (ENNReal.sum_le_tsum (F.image (s.rep (f.point (y,z)))))
  rw [Finset.sum_image hi]
  apply le_of_eq
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [s.tie_T (s.rep_tie _ _)]
  by_cases hu : s.T u (f.point (y,z)) ∈ E j
  · simp [lowReading, hu]
  · rw [lowReading, ite_eq_right hu, ite_eq_right hu]
    rfl

end HTPair.V
