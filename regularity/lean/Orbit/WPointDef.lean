import Orbit.WObs

/-! Target Gram integrand in terms of the bump and proximity marks. -/
noncomputable section
namespace HTOrbit.Grid

variable {d : Shape} {n : ℕ}

def pointTarget (G : Grid d n) (i j : Fin d.p) (g h : D d)
    (W V : Weight d) (x : E d) : ℝ :=
  if i = j then G.amp^2/(2*(d.p:ℝ)) * avg (fun k : Fin n =>
    G.total (g x)^2 * near n k.val (g x) (h x) * W k.val x * V k.val x) else 0

end HTOrbit.Grid
