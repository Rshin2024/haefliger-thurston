import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Uniform approximation by a separating class of observations -/

noncomputable section
namespace HTOrbit.Mx

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]

/-- Constants, sums and products make the observation class a real
subalgebra. The output uses the original membership predicate. -/
theorem exists_observation_near (P : C(Y, ℝ) → Prop)
    (hc : ∀ c : ℝ, P (ContinuousMap.const Y c))
    (ha : ∀ {f g}, P f → P g → P (f + g))
    (hm : ∀ {f g}, P f → P g → P (f * g))
    (hs : ∀ x y : Y, x ≠ y → ∃ f : C(Y, ℝ), P f ∧ f x ≠ f y)
    (f : C(Y, ℝ)) (ε : ℝ) (he : 0 < ε) :
    ∃ g : C(Y, ℝ), P g ∧ ‖g - f‖ < ε := by
  let A : Subalgebra ℝ C(Y, ℝ) := {
    carrier := {f | P f}
    add_mem' := fun hf hg => ha hf hg
    mul_mem' := fun hf hg => hm hf hg
    algebraMap_mem' := fun c => hc c }
  have hA : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨u,hu,hu'⟩ := hs x y hxy
    exact ⟨u, ⟨u,hu,rfl⟩, hu'⟩
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    A hA f ε he
  exact ⟨g,g.property,hg⟩

end HTOrbit.Mx
