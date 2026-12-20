import Orbit.AInput
import Orbit.MBar

/-! Detect a chosen ordered tuple while killing the inactive tuples
in the same finite bar relation. -/
noncomputable section
namespace HTOrbit

def GDetect (d : Shape) : Prop :=
  ∀ (F f : Fin d.p → Maps d), (∀ i, uniformD (F i)) → (∀ i, uniformD (f i)) →
    (∀ i j, i ≠ j → ∀ n x, F i n x = x ∨ F j n x = x) →
    (∀ i, flat (forms (F i) - forms (f i))) → Experiment f →
    ∀ H : Finset (Maps d), (∀ a ∈ H, uniformD a) →
    ∃ ω : (Fin d.p → Maps d) → ℝ,
      (∀ b : Fin (d.p+1) → Maps d, (∀ i, b i ∈ H) →
        ∑ j : Fin (d.p+2), (-1:ℝ)^j.val * ω (M.face j b) = 0) ∧
      (∀ σ : Equiv.Perm (Fin d.p), ω (F ∘ σ) = if σ = 1 then 1 else 0) ∧
      (∀ b, (∀ i, uniformD (b i)) → (∃ i, flat (forms (b i))) → ω b = 0)

end HTOrbit
