import Family.GForget
import Family.MDefs

/-! The two successive vertex ratios read a plot triangle as a bar generator. -/
noncomputable section
namespace HTFamily.G
open FiniteOrderTools.Strip

variable {d : ℕ}

def read (p : P d 2) : M.Two d := M.edge (ratio p 0 1) (ratio p 1 2)

def readLin (d : ℕ) : (plots d).Ch 2 →ₗ[ℤ] M.Two d := Finsupp.linearCombination ℤ read

theorem read_gen (p : P d 2) : readLin d ((plots d).gen p) = read p := by
  change Finsupp.linearCombination ℤ read (Finsupp.single p 1) = read p
  rw [Finsupp.linearCombination_single, one_smul]

theorem read_boundary (p : P d 3) :
    readLin d ((plots d).d 2 ((plots d).gen p)) =
      M.bd (ratio p 0 1) (ratio p 1 2) (ratio p 2 3) := by
  have face (i : Fin 4) : readLin d ((plots d).gen ((plots d).face (k := 2) i p)) =
      M.edge (ratio p (i.succAbove 0) (i.succAbove 1))
        (ratio p (i.succAbove 1) (i.succAbove 2)) := by
    refine (read_gen (p.pull i.succAbove)).trans ?_
    rw [read, ratio_pull, ratio_pull]
  erw [(plots d).d_gen (k := 2) p]
  rw [map_sum, Fin.sum_univ_four]
  simp only [map_zsmul, face]
  change (1 : ℤ) • M.edge (ratio p 1 2) (ratio p 2 3) +
      (-1 : ℤ) • M.edge (ratio p 0 2) (ratio p 2 3) +
      (1 : ℤ) • M.edge (ratio p 0 1) (ratio p 1 3) +
      (-1 : ℤ) • M.edge (ratio p 0 1) (ratio p 1 2) = _
  simp only [M.bd, ratio_chain, one_smul, neg_one_smul, sub_eq_add_neg]

end HTFamily.G
