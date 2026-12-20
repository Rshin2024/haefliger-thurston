import Pair.VBase

/-! # Fiberwise linear relations preserved by the selected column -/
namespace HTPair.V
open MeasureTheory
open scoped ENNReal

variable {G J Y Z : Type} [Group G] [MeasurableSpace Y] [MeasurableSpace Z]
    {s : HTOrbit.V.Space G} {ν : Measure Y} {σ : Measure Z}

structure Selected (f : Fiber s ν σ) (K : J → s.X → G → ℝ)
    (C : Set (Y × Z)) (y : Y) (W : J → G → ℝ) : Prop where
  bound : ∀ j, ∃ c : ℝ, ∀ D : Finset G,
    (∀ a ∈ D, ∀ b ∈ D, f.tie y a b → a = b) → (∑ a ∈ D, (W j a)^2) ≤ c
  zero : ∀ j u, (∀ z, (y,z) ∈ C → ∀ b, f.raw K j u y z b = 0) → W j u = 0
  eq : ∀ j u k v, (∀ z, (y,z) ∈ C → ∀ b,
    f.raw K j u y z b = f.raw K k v y z b) → W j u = W k v
  add : ∀ j u k v l a, (∀ z, (y,z) ∈ C → ∀ b,
    f.raw K j u y z b = f.raw K k v y z b + f.raw K l a y z b) →
    W j u = W k v + W l a
  hit : ∀ j (c : ℝ), 0 < c →
    (∀ z, (y,z) ∈ C → ∀ b, f.tie y b 1 → c ≤ f.raw K j 1 y z b) →
    (∀ z, (y,z) ∈ C → ∀ b, ¬ f.tie y b 1 → f.raw K j 1 y z b = 0) →
    c/2 ≤ W j 1

def Selection (G J : Type) [Group G] : Prop :=
  ∀ (s : HTOrbit.V.Space G) (K : J → s.X → G → ℝ), HTOrbit.V.Rows s K →
  ∀ {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {ν : Measure Y} {σ : Measure Z} [IsFiniteMeasure ν] [IsProbabilityMeasure σ]
    (f : Fiber s ν σ) (B : Set Y), MeasurableSet B → 0 < ν B →
  ∀ (C : Set (Y × Z)), MeasurableSet C → (∀ᵐ p ∂ν.prod σ, p ∈ C) →
    ∃ y ∈ B, ∃ W : J → G → ℝ, Selected f K C y W

end HTPair.V
