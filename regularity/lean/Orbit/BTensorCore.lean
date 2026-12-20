import Orbit.Profile
import Orbit.BEpsBase

/-! The finite coordinate sums for simultaneous tensor pullback. -/
noncomputable section
namespace HTOrbit.B

variable {d : Shape}

/-- Read a rectangular table of basis indices by columns instead of rows. -/
private def flipTable (d : Shape) :
    (Fin d.d → I d → I d) ≃ (I d → Ind d) where
  toFun q i l := q l i
  invFun α l i := α i l
  left_inv _ := rfl
  right_inv _ := rfl

def tensorEntry (A : Matrix d) (α β : I d → Ind d) : ℝ :=
  ∏ i : I d, ∏ l : Fin d.d, (A (basis (α i l))) (β i l)

theorem tensorEntry_contract (A : Matrix d) (β : I d → Ind d) :
    (∑ α : I d → Ind d, (∏ l : Fin d.d, eps (fun i => α i l)) * tensorEntry A α β) =
      ∏ l : Fin d.d, ∑ q : I d → I d, eps q * ∏ i : I d, (A (basis (q i))) (β i l) := by
  rw [Fintype.prod_sum (κ := fun _ : Fin d.d => I d → I d)
    (fun l q => eps q * ∏ i : I d, (A (basis (q i))) (β i l))]
  rw [← Equiv.sum_comp (flipTable d) (fun α =>
    (∏ l : Fin d.d, eps (fun i => α i l)) * tensorEntry A α β)]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.prod_mul_distrib, tensorEntry, Finset.prod_comm]
  rfl

theorem tensorEntry_expand (A : Matrix d) (v : I d → Tensor d) (α : I d → Ind d) :
    (∏ i : I d, pull A (v i) (α i)) =
      ∑ β : I d → Ind d, tensorEntry A α β * ∏ i : I d, v i (β i) := by
  unfold pull
  rw [Fintype.prod_sum (κ := fun _ : I d => Ind d) (fun i j =>
    (∏ l : Fin d.d, (A (basis (α i l))) (j l)) * v i j)]
  apply Finset.sum_congr rfl
  intro β _
  exact Finset.prod_mul_distrib

end HTOrbit.B
