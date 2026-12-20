import Uniform.Transfer
import HTSmooth

/-! # Smooth specialization of the uniform path fiber -/
noncomputable section
namespace RegularityProfile
open scoped Topology

theorem smooth_through (n : ℕ) : Through (Fiber ⊤ le_top n) (2*n) :=
  carry_through (atTopFiber n) (PlainHaefliger.any_point n)

theorem smooth_fill (n : ℕ) (hn : 0 < n) : Fill (Fiber ⊤ le_top n) (2*n) :=
  carry_fill (atTopFiber n) (PlainHaefliger.round_extension n hn)

theorem smooth_result : ConnectedInRange ⊤ le_top :=
  fun n _ => smooth_through n

theorem smooth_extensions : SphereProperty ⊤ le_top :=
  fun n hn => smooth_fill n hn

#print axioms smooth_result
#print axioms smooth_extensions

end RegularityProfile
