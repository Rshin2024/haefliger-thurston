import Orbit.WAxisPoint
import Orbit.WSeq

/-! Axis approximation for each witness in the chosen sequence. -/
noncomputable section
namespace HTOrbit.WSeq

variable {d : Shape} {x : E d} {r δ β a L : ℝ}

theorem axis_approx (S : WSeq x r δ β a L) (i : Fin d.p) :
    err (forms (S.f i) - (fun m y => (S.G m).read (S.z m) i 1 1 y • axis i)) :=
  axis_approx_of i S.hη S.data S.valid S.close (fun m => S.approx m i)

end HTOrbit.WSeq
