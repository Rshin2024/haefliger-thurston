import Orbit.GForget
import Orbit.MBar

/-! # Reading a plot boundary as an integral bar boundary

Each adjacent vertex pair gives one factor. Deleting a vertex either
shifts a pair, joins two successive factors, or leaves a pair unchanged.
-/
noncomputable section
namespace HTOrbit.G
open FiniteOrderTools.Strip

variable {d : Shape} {k : ℕ}

def consecutive (u : P d k) : Fin k → D d :=
  fun i => ratio u i.castSucc i.succ

/-- The interior face multiplies the two ratios in their original order. -/
theorem consecutive_face (u : P d (k+1)) (j : Fin (k+2)) :
    consecutive (u.pull j.succAbove) = M.face j (consecutive u) := by
  funext i
  rw [consecutive,ratio_pull,M.face]
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left h,j.succAbove_of_le_castSucc i.castSucc h,
      j.succAbove_of_le_castSucc i.succ (h.trans (Nat.le_succ _))]
    rfl
  rw [ite_eq_right h,j.succAbove_of_castSucc_lt i.castSucc (Nat.lt_of_not_ge h)]
  by_cases he : j.val = i.val + 1
  · rw [ite_eq_left he,j.succAbove_of_le_castSucc i.succ he.le]
    exact (ratio_chain u i.castSucc.castSucc i.succ.castSucc i.succ.succ).symm
  rw [ite_eq_right he,j.succAbove_of_castSucc_lt i.succ (by change i.val + 1 < j.val; omega)]
  rfl

def readLin (d : Shape) (k : ℕ) : (plots d).Ch k →ₗ[ℤ] M.Bar (D d) k :=
  Finsupp.linearCombination ℤ fun u : P d k => Finsupp.single (consecutive u) 1

theorem read_gen (u : P d k) :
    readLin d k ((plots d).gen u) = Finsupp.single (consecutive u) 1 := by
  erw [readLin,Obj.gen,Finsupp.linearCombination_single,one_smul]

theorem read_boundary (u : P d (k+1)) :
    readLin d k ((plots d).d k ((plots d).gen u)) = M.bd (consecutive u) := by
  erw [(plots d).d_gen (k := k) u]
  rw [map_sum,M.bd]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  exact congrArg (fun x => (-1:ℤ)^j.val • x)
    ((read_gen (u.pull j.succAbove)).trans (by rw [consecutive_face]))

/-- Every plot filling supplies a finite integral bar certificate. -/
theorem read_sum (w : (plots d).Ch (k+1)) :
    readLin d k ((plots d).d k w) = ∑ i ∈ w.support, w i • M.bd (consecutive i) := by
  conv_lhs => rw [Obj.expand w,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_zsmul,map_zsmul]
    exact congrArg (fun x => w i • x) (read_boundary i)

end HTOrbit.G
