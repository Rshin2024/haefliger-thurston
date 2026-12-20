import Orbit.VHilbert

/-! Squared coordinates of a Hilbert vector as nonnegative extended-real sums. -/
noncomputable section
namespace HTOrbit.V

theorem trace_sq {I : Type} (v : H I) :
    (∑' a : I, ENNReal.ofReal ((v a)^2)) = ENNReal.ofReal (‖v‖^2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (sq_summable v), sq_tsum]

theorem trace_prod {I J : Type} (v : H (J × I)) :
    (∑' j : J, ∑' a : I, ENNReal.ofReal ((v (j, a))^2)) = ENNReal.ofReal (‖v‖^2) :=
  (ENNReal.tsum_prod' (f := fun p : J × I => ENNReal.ofReal ((v p)^2))).symm.trans
    (trace_sq v)

end HTOrbit.V
