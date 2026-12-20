import Peak.Base

/-! Polarization vectors at a target point and after changing variables. -/
noncomputable section
namespace Peak
variable {d : Shape}

def rQ (b : D d) (θ x : E d) : E d :=
  trans (fderiv ℝ (b : E d → E d) x) θ

def rR (b : D d) (θ x : E d) : E d :=
  dual (rQ b θ x)

def rT (a h : D d) (θ y : E d) : E d :=
  fderiv ℝ (h : E d → E d) (h⁻¹ y) (rR a θ (h⁻¹ y))

end Peak
