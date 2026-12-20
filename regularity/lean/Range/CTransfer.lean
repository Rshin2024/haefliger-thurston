import Range.CChain
import Range.CSmall
import Range.CSmooth
import Range.CJointRead
import Range.CGeom

/-! # From continuous plot fillings to finite-order framed homotopy -/

namespace HTRange
open FiniteOrderTools FiniteGerms
open FiniteDirect (order)
open scoped Topology

namespace C

def tinyPart (n r : ℕ) : Strip.Part (strip (X n r Set.univ)) where
  mem x := Tiny x
  stable u x hx := movieTiny_pull (x := x) hx u

end C

variable [FiniteDirect.Regularity]

/-- A continuous-jet filling can be made jointly regular by subtracting the
two correction chains on its already jointly regular boundary. -/
theorem joint_of_fill {n p : ℕ} (hr : 2 ≤ order)
    (h : ∀ j : ℕ, j ≤ p → Fill (X n order Set.univ) j) :
    Strip.Acyclic (FiniteTransport.Box.transports n) p := by
  apply transports_of_joint
  exact C.relative (affineX n order Set.univ) (C.movieX n order hr)
    (jointPart n) (C.tinyPart n order) (fun hx v => jointPart_read hx v)
    (fun _ hx => hx) (fun x hx => C.movieX_false (x := x) hr hx)
    (fun x hx => C.movieX_true_joint (x := x) hr hx)
    (fun x hx hj v => C.movieX_run_joint (x := x) hr hx hj v)
    (fun z => C.divide_tiny z) (strip_of_fill fun j _ hj => h j hj)

/-- Continuous plot acyclicity through p suffices for the entire framed range. -/
theorem framed_of_fill (n p : ℕ) (hn : 0 < n) (hr : 2 ≤ order)
    (h : ∀ j : ℕ, j ≤ p → Fill (X n order Set.univ) j)
    (x : PlainFiniteHaefliger.Framed n) (k : ℕ) (hk : k ≤ n+p) :
    Subsingleton (π_ k (PlainFiniteHaefliger.Framed n) x) :=
  framed_of_joint n p hn (joint_of_fill hr h) x k hk

end HTRange
