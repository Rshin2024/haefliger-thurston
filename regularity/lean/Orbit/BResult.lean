import Orbit.BSelected
import Orbit.VSelection

/-! # A real determinant detector for every finite bar relation -/
namespace HTOrbit

/-- In dimension n, use n colors and all tensor slots of the order-d
logarithmic Jacobian. The selection and subgroup hypotheses are discharged. -/
theorem gdetect (d : Shape) : GDetect d :=
  gdetect_of_selection d (fun G _ _ => V.selection G (G × I d × Ind d))

#print axioms gdetect

end HTOrbit

