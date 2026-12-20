import Family.Base

/-! Data recorded at each point of the probe net. -/
noncomputable section
namespace HTFamily.P

variable {d : ℕ}
abbrev N (d : ℕ) : ℝ := ((2*d : ℕ) : ℝ)

def jet (g : D d) (x : E d) : Option (I d) → E d
  | none => g x
  | some i => fderiv ℝ (g : E d → E d) x (basis i)

abbrev slots (d : ℕ) : ℕ := 2 * ((2*d+1) * (2*d)) + 1

end HTFamily.P
