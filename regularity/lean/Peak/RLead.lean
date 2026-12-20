import Peak.Base

/-! The term containing the highest derivative in the pullback of the log Jacobian. -/
noncomputable section
namespace Peak

variable {d : Shape}

def rLead (g h : D d) (x : E d) : Tensor d :=
  fun l => iteratedFDeriv ℝ d.d (fun y => Real.log |jac g y|) (h x)
    (fun j => fderiv ℝ (h : E d → E d) x (basis (l j)))

end Peak
