import Orbit.Base
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The alternating coordinate tensor of the standard real basis. -/
noncomputable section
namespace HTOrbit.B

def eps {d : Shape} (q : I d → I d) : ℝ :=
  (_root_.Matrix.of fun i j : I d => if q i = j then (1 : ℝ) else 0).det

@[simp] theorem eps_id (d : Shape) : eps (d := d) id = 1 := by
  unfold eps
  convert _root_.Matrix.det_one (n := I d) (R := ℝ) using 2
  ext i j
  simp only [_root_.Matrix.of_apply, id_eq, _root_.Matrix.one_apply]

end HTOrbit.B
