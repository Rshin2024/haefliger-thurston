import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import TransportCore.AssemblyRows
import TransportCore.AssemblyMatching

/-! A graded horizontal differential with locally finite rows and uniformly
bounded incoming coefficients. Extra zero entries in incoming sets are harmless. -/
noncomputable section
namespace HTFirst

structure Horizontal (T : Type) where
  deg : T → ℕ
  row : T → T →₀ ℤ
  incoming : T → Finset T
  covers : ∀ t u, row t u ≠ 0 → t ∈ incoming u
  bound : ∃ N : ℕ, (∀ u, (incoming u).card ≤ N) ∧ ∀ t u, (row t u).natAbs ≤ N
  step : ∀ t u, row t u ≠ 0 → deg t = deg u + 1
  sq : ∀ t v, ∑ u ∈ (row t).support, row t u * row u v = 0

namespace Horizontal
variable {T G : Type} [AddCommGroup G] (D : Horizontal T)

def gather : (T → G) →+ (T → G) where
  toFun x u := ∑ t ∈ D.incoming u, D.row t u • x t
  map_zero' := by ext u; simp
  map_add' x y := by ext u; simp [smul_add, Finset.sum_add_distrib]

theorem gather_apply (x : T → G) (u : T) :
    D.gather x u = ∑ t ∈ D.incoming u, D.row t u • x t := rfl

end Horizontal
end HTFirst
