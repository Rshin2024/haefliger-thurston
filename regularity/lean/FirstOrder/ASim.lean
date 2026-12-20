import FirstOrder.Model

/-! Positive similarities used for transport placement. -/

noncomputable section
namespace HTFirst.A
open FiniteTransport

variable {n : ℕ}

def sim (c : E n) (l : ℝ) (hl : 0 < l) : Equiv.Perm (E n) where
  toFun x := c + l • x
  invFun x := l⁻¹ • (x - c)
  left_inv x := by
    change l⁻¹ • (c + l • x - c) = x
    rw [add_sub_cancel_left, inv_smul_smul₀ hl.ne']
  right_inv x := by
    change c + l • l⁻¹ • (x - c) = x
    rw [smul_inv_smul₀ hl.ne', add_comm, sub_add_cancel]

lemma sim_apply (c : E n) (l : ℝ) (hl : 0 < l) (x : E n) :
    sim c l hl x = c + l • x := rfl

lemma sim_symm_apply (c : E n) (l : ℝ) (hl : 0 < l) (x : E n) :
    (sim c l hl).symm x = l⁻¹ • (x - c) := rfl

end HTFirst.A
