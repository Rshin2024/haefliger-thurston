import FirstOrder.Base

/-! Compact isotopies with cofinite spatial derivative bounds. -/
noncomputable section
namespace HTFirst.Local
open FiniteTransport Filter
open scoped ContDiff Topology

def Near {n : ℕ} (f : E n → E n) (ε : ℝ) : Prop :=
  ∀ x, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ (E n)‖ ≤ ε

structure Actor (n : ℕ) (I : Type) where
  path : I → ℝ → Equiv.Perm (E n)
  start : ∀ i, path i 0 = 1
  support : ∀ i, ∃ R : ℝ, ∀ t x, R < ‖x‖ → path i t x = x
  smooth : ∀ i, ContDiff ℝ 1 (fun q : ℝ × E n => path i q.1 q.2)
  back : ∀ i, ContDiff ℝ 1 (fun q : ℝ × E n => (path i q.1).symm q.2)
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ t,
    Near (path i t) ε ∧ Near (path i t).symm ε

def Actor.toPerm {n : ℕ} {I : Type} (A : Actor n I) (i : I) := A.path i 1

end HTFirst.Local
