import Peak.GMany
import Peak.GRank
import Peak.GTransportRank
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# The first color count in the upper range

For n ≥ 2(r−1), the first p with n ≤ p(r−1) is
1 + (n−1)/(r−1), using natural division. This makes every lower degree
available from the strict range and gives one witness to failure.
-/
noncomputable section
namespace Peak.G
open Cardinal
open scoped Topology TensorProduct nonZeroDivisors

def Obstruction : Prop := ∀ d : Shape, M.IndependentFamily d

/-- The first possible nonzero degree, written using natural division. -/
abbrev Top (n r : ℕ) := n + ((n-1)/(r-1)+1)

theorem first_color (n r : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n) (p : ℕ) :
    (n-1)/(r-1)+1 ≤ p ↔ n ≤ p*(r-1) := by
  rw [← Nat.lt_iff_add_one_le,Nat.div_lt_iff_lt_mul (by omega)]
  omega

abbrev endpoint (n r : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n) : Shape where
  n := n
  d := r-1
  p := (n-1)/(r-1)+1
  hd := by omega
  lo := hn
  hi := (first_color n r hr hn _).mp le_rfl
  hp := by
    have h := (first_color n r hr hn 1).not.mpr (by simp; omega)
    omega

theorem endpoint_low (n r : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n) :
    ((endpoint n r hr hn).p - 1)*(endpoint n r hr hn).d < (endpoint n r hr hn).n := by
  simpa only [endpoint,Nat.add_sub_cancel] using HTRange.strict_div (r := r)
    (n := n) (by omega)

abbrev Fiber (n r : ℕ) := @PlainFiniteHaefliger.Framed ⟨r-1⟩ n

theorem topIndex {n r : ℕ} (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n) :
    Nontrivial (Fin (Top n r)) :=
  rankIndex (endpoint n r hr hn)

theorem rank_Q {d : Shape} (low : (d.p-1)*d.d < d.n)
    (h : M.IndependentFamily d) (x : Space d) :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ (d.n+d.p) (Space d) x)) = 2 ^ ℵ₀ := by
  let A := Additive (π_ (d.n+d.p) (Space d) x)
  have step := IsLocalizedModule.rank_eq ℤ⁰ le_rfl (TensorProduct.mk ℤ ℚ A 1)
  have bridge := IsLocalization.rank_eq ℚ ℤ⁰ (N := ℚ ⊗[ℤ] A) le_rfl
  refine bridge.trans (Eq.trans ?_ (rank low (joint_many h) x))
  convert step using 2
  exact Subsingleton.elim _ _

end Peak.G
