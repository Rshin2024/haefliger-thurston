import Pair.GBase
import Pair.MDefs

/-! # The first transport and homotopy degrees at finite integer regularity -/
noncomputable section
namespace HTPair

/-- Natural division gives the ceiling of n/(r−1) when n > 0 and r ≥ 2. -/
abbrev firstPlotDegree (n r : ℕ) := max 2 ((n-1)/(r-1)+1)

abbrev firstDegree (n r : ℕ) := n + firstPlotDegree n r

theorem firstPlotDegree_le (n r k : ℕ) (hr : 2 ≤ r) (hn : 0 < n) :
    firstPlotDegree n r ≤ k ↔ 2 ≤ k ∧ n ≤ k*(r-1) := by
  have e : (n-1)/(r-1)+1 ≤ k ↔ n ≤ k*(r-1) := by
    rw [← Nat.lt_iff_add_one_le, Nat.div_lt_iff_lt_mul (by omega)]
    omega
  rw [firstPlotDegree,max_le_iff,e]

theorem firstPlotDegree_low (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (lo : n < 2*(r-1)) : firstPlotDegree n r = 2 :=
  le_antisymm ((firstPlotDegree_le n r 2 hr (by omega)).mpr ⟨le_rfl,lo.le⟩)
    (le_max_left _ _)

theorem firstPlotDegree_high (n r : ℕ) (hr : 2 ≤ r) (hi : 2*(r-1) ≤ n) :
    firstPlotDegree n r = (n-1)/(r-1)+1 := by
  have hl : 1 ≤ (n-1)/(r-1) := by
    rw [Nat.le_div_iff_mul_le (by omega),one_mul]
    omega
  exact max_eq_right (by omega)

theorem firstDegree_le (n r : ℕ) (hr : 2 ≤ r) (hn : 2 ≤ n) :
    firstDegree n r ≤ 2*n := by
  rw [firstDegree,two_mul]
  exact Nat.add_le_add_left ((firstPlotDegree_le n r n hr (by omega)).mpr
    ⟨hn,Nat.le_mul_of_pos_right _ (by omega)⟩) n

instance degree_index (n r : ℕ) : Nontrivial (Fin (firstDegree n r)) := by
  have hi : 2 ≤ firstDegree n r :=
    (le_max_left _ _).trans (Nat.le_add_left _ _)
  exact ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩⟩

namespace G

def Obstruction : Prop := ∀ d : Shape, M.IndependentFamily d

abbrev Fiber (n r : ℕ) := @PlainFiniteHaefliger.Framed ⟨r-1⟩ n

abbrev setting (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) (lo : n < 2*(r-1)) : Shape :=
  ⟨n,r-1,Nat.sub_pos_of_lt hr,lo,hn⟩

end G
end HTPair
