import FiniteCritical.GridRegular
import FiniteCritical.Cover
import FiniteCritical.OverlapReach
import FiniteCritical.OverlapVolume

/-! # Choosing a Whitney grid and its assignment

The cover and bump constants are chosen before the tolerance. The expansion
factor can then be fixed before the family of maps. The volume threshold is
chosen after that family, but before the open set or its index type.
-/

noncomputable section
namespace Critical.GridBuild

open Set Metric MeasureTheory Critical.Overlap

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [ν.IsAddHaarMeasure]

/-- One choice of threshold works for every regular grid of the given overlap,
even when the index type is selected only afterwards. -/
theorem uniform_weights {N M : ℕ} [NeZero N] {θ L v₀ : ℝ} (g : Fin N → X ≃ X)
    (hθ : 0 < θ) (hL : 0 < L) (hv₀ : 0 < v₀)
    (hexp : Critical.Cover.Expands ν (fun i => ⇑(g i)) L v₀)
    (hcost : 18 ^ Module.finrank ℝ X * (M:ℝ) / L ≤ θ / 2)
    (hlip : ∀ i x y, dist (g i x) (g i y) ≤ 2 * dist x y) :
    ∃ v₁ : ℝ, 0 < v₁ ∧
      ∀ (O : Set X), ν.real O ≤ v₁ →
      ∀ (I : Type) (r : ℕ) (K : ℝ) (P : Grid I O r M K), Regular P →
        ∃ p : I → Fin N → ℝ, Weights P g p θ := by
  obtain ⟨v₁,hv₁,hdual⟩ := Critical.Cover.dual_of_packing_uniform.{0,0,0} ν
    (by positivity : 0 ≤ (M:ℝ)) hθ hL hv₀ hexp hcost (fun i => (g i).injective) hlip
  refine ⟨v₁,hv₁,?_⟩
  intro O hvol I r K P R
  obtain ⟨C, -, hbig, -⟩ := R.geometry
  apply weights_of_dual P
  apply hdual O R.unit hvol I P.big C.center C.rad R.overlap
  · rw [hbig]; exact C.big_nonempty
  · exact fun q => R.unit (C.member q)
  · exact C.positive
  · rw [hbig]; exact C.big_subset_ball
  · exact C.inner_subset
  · exact C.disjoint

/-- Full grid and assignment, with the constants in their required order. -/
theorem exists_assigned_grid [Nontrivial X] (r : ℕ) :
    ∃ M : ℕ, ∃ K : ℝ, 1 ≤ K ∧ ∀ θ : ℝ, 0 < θ →
      ∃ L : ℝ, 1 < L ∧
      ∀ (N : ℕ) [NeZero N] (g : Fin N → X ≃ X) (v₀ : ℝ), 0 < v₀ →
      Critical.Cover.Expands ν (fun i => ⇑(g i)) L v₀ →
      (∀ i x y, dist (g i x) (g i y) ≤ 2 * dist x y) →
      ∃ v₁ : ℝ, 0 < v₁ ∧ ∀ O : Set X, IsOpen O → O ⊆ closedBall 0 1 → ν.real O ≤ v₁ →
        ∃ I : Type, ∃ P : Grid I O r M K, Regular P ∧
          ∃ p : I → Fin N → ℝ, Weights P g p θ := by
  obtain ⟨M,K,hK,grid⟩ := exists_regular_grid X r
  refine ⟨M,K,hK,fun θ hθ => ?_⟩
  obtain ⟨L,hL,hcost⟩ := Critical.Cover.choose_factor (Module.finrank ℝ X) M hθ
  refine ⟨L,hL,?_⟩
  intro N _ g v₀ hv₀ hexp hlip
  obtain ⟨v₁,hv₁,assign⟩ := uniform_weights ν g hθ (zero_lt_one.trans hL) hv₀ hexp hcost hlip
  refine ⟨v₁,hv₁,fun O hO hunit hvol => ?_⟩
  obtain ⟨I,P,R⟩ := grid O hO hunit
  exact ⟨I,P,R,assign O hvol I r K P R⟩

/-- For the actual enlargement, the small-volume condition can instead be
imposed on the original exceptional set. No grid or weights have to be chosen
before that set. -/
theorem exists_assigned_enlargement [Nontrivial X] (r : ℕ) :
    ∃ M : ℕ, ∃ K : ℝ, 1 ≤ K ∧ ∀ θ : ℝ, 0 < θ →
      ∃ L : ℝ, 1 < L ∧
      ∀ (N : ℕ) [NeZero N] (g : Fin N → X ≃ X) (v₀ : ℝ), 0 < v₀ →
      Critical.Cover.Expands ν (fun i => ⇑(g i)) L v₀ →
      BiLip g 2 →
      (∀ i, Differentiable ℝ (g i)) → (∀ i, Differentiable ℝ (g i).symm) →
      (∀ i x, dist (g i x) x ≤ 1/32) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ E : Set X, IsOpen E → E ⊆ closedBall 0 (5/8) →
        ν E ≤ ENNReal.ofReal δ →
        ∃ I : Type, ∃ P : Grid I (enlarge g E) r M K, Regular P ∧
          ∃ p : I → Fin N → ℝ, Weights P g p θ := by
  obtain ⟨M,K,hK,chooseL⟩ := exists_assigned_grid ν r
  refine ⟨M,K,hK,fun θ hθ => ?_⟩
  obtain ⟨L,hL,hassign⟩ := chooseL θ hθ
  refine ⟨L,hL,?_⟩
  intro N _ g v₀ hv₀ hexp hbi hf hb hsmall
  obtain ⟨v₁,hv₁,assign⟩ := hassign N g v₀ hv₀ hexp hbi.fwd
  obtain ⟨δ,hδ,hvol⟩ := hbi.volume_small ν hf hb hv₁
  refine ⟨δ,hδ,fun E hE hunit hsize => ?_⟩
  apply assign (enlarge g E) (hbi.isOpen hE) (enlarge_unit hunit hsmall)
  exact ENNReal.toReal_le_of_le_ofReal hv₁.le (hvol E hE.measurableSet hsize)

end Critical.GridBuild
