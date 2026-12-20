import Orbit.MxActors
import Orbit.MxAe

/-! Transfer of the derivative cocycle and uniform bounds to the limiting measure. -/
namespace HTOrbit.Mx
open MeasureTheory Filter Metric
open scoped Topology

theorem actor_laws {d : Shape} {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {N : ℕ → ℕ} {R : ℝ} {marks : ℕ → ℕ → E d → Y} {μ : Measure Y} [IsFiniteMeasure μ]
    (hw : ∀ W : C(Y,ℝ), Tendsto (fun m => avg fun k : Fin (N m) =>
      ∫ x in closedBall (0 : E d) R, W (marks m k.val x)) (hyperfilter ℕ).toFilter
      (𝓝 (∫ y, W y ∂μ)))
    {G : Type} [Group G] (a : G →* Maps d) (ha : ∀ g, uniformD (a g))
    (T : G → Y → Y) (A : G → Y → Matrix d)
    (hT : ∀ g, Continuous (T g)) (hA : ∀ g, Continuous (A g))
    (hTm : ∀ g m k x, T g (marks m k x) = marks m k (a g m x))
    (hAm : ∀ g m k x, A g (marks m k x) = fderiv ℝ (a g m : E d → E d) x) :
    (∀ g, ∀ᵐ y ∂μ, 0 < (A g y).det) ∧
    (∀ g h, ∀ᵐ y ∂μ, A (g*h) y = A g (T h y) * A h y) ∧
    (∀ᵐ y ∂μ, A 1 y = 1) ∧
    (∀ g, ∃ C : ℝ, 0 < C ∧ ∀ᵐ y ∂μ,
      ‖A g y‖ ≤ C ∧ (A g y).det ≤ C ∧ (A g y).det⁻¹ ≤ C) := by
  have hc : ∀ s : Set Y, IsClosed s → (∀ m k x, marks m k x ∈ s) → ∀ᵐ y ∂μ, y ∈ s :=
    fun _ hs h => of_weak hw hs h
  have bounds (g : G) : ∃ C : ℝ, 0 < C ∧ ∀ᵐ y ∂μ,
      ‖A g y‖ ≤ C ∧ (A g y).det ≤ C ∧ C⁻¹ ≤ (A g y).det := by
    obtain ⟨C,hC,h⟩ := actor_bound (ha g)
    have hd : Continuous (fun y => (A g y).det) :=
      ContinuousLinearMap.continuous_det.comp (hA g)
    refine ⟨C, zero_lt_one.trans_le hC, hc
      {y | ‖A g y‖ ≤ C ∧ (A g y).det ≤ C ∧ C⁻¹ ≤ (A g y).det} ?_ ?_⟩
    · exact (isClosed_le (hA g).norm continuous_const).inter
        ((isClosed_le hd continuous_const).inter (isClosed_le continuous_const hd))
    · intro m k x
      simp only [Set.mem_ofPred_eq, hAm]
      exact h m x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    obtain ⟨C,hC,h⟩ := bounds g
    exact h.mono fun _ hy => (inv_pos.mpr hC).trans_le hy.2.2
  · intro g h
    refine hc {y | A (g*h) y = A g (T h y) * A h y}
      (isClosed_eq (hA (g*h)) (((hA g).comp (hT h)).mul (hA h))) ?_
    intro m k x
    simp only [Set.mem_ofPred_eq, hTm, hAm, map_mul]
    exact actor_mul (ha g) (ha h) m x
  · refine hc {y | A 1 y = 1} (isClosed_eq (hA 1) continuous_const) ?_
    intro m k x
    rw [Set.mem_ofPred_eq, hAm, map_one]
    exact fderiv_id
  · intro g
    obtain ⟨C,hC,h⟩ := bounds g
    exact ⟨C,hC,h.mono fun _ hy => ⟨hy.1,hy.2.1,
      (inv_anti₀ (inv_pos.mpr hC) hy.2.2).trans_eq (inv_inv C)⟩⟩

end HTOrbit.Mx
