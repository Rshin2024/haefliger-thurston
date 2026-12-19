import FourierClusters
/-!
# Polynomial transfer and signed linear estimates for the Fourier clusters

The remaining hypotheses are the formal resolution rows and filler.
Both geometric graph and prism hypotheses have been discharged.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Schedule
open Smooth Prefix.Graded Wall Wall.Tuples Wall.Pool Wall.Tuples.Cluster
open HaefligerThurston.Refinement.Tuples
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n : ℕ}
    {G : Type} [Monoid G] (s : Schedule ι H n) (π : Projection ι G)
    {h : I → ℕ} {k j m r p l M : ℕ}
    {B : Labels h p} {Y : Matrix (shape (F ι H n)) h} {u : Y.Filler}

theorem transfer_bound
    (d : (s.formal.pool (poly M)).rows B Y.row r)
    (f : (s.formal.pool (poly M)).fast B Y u j) :
    ((s.actual π).pool (poly M)).rows B (transfer (π.evaluate s.t) Y).row (rowCost r p) ∧
    ((s.actual π).pool (poly M)).fast B (transfer (π.evaluate s.t) Y)
      (transfer_fill (π.evaluate s.t) Y (π.sectionAt H n s.t) u) (fillCost r j p) :=
  Wall.Tuples.transfer_bound (ω:=π.evaluate s.t) (σ:=π.sectionAt H n s.t)
    (s.flow_graph π) (s.log_graph π) d f

theorem linear_transfer
    (d : (s.formal.pool (poly M)).rows B Y.row r)
    (f : (s.formal.pool (poly M)).fast B Y u j)
    (e : l < p) {z : I →₀ Normal G} (g : Terms (items (poly M) (s.actual π) B k l) m z) :
    Terms (items (poly M) (s.actual π) B (k+rowCost r p+3) (l-1))
      (m * allowance M (k+rowCost r p+3)) ((transfer (π.evaluate s.t) Y).d z) ∧
    Terms (items (poly M) (s.actual π) B (k+fillCost r j p) (l+1))
      (m * allowance M (k+fillCost r j p))
      ((transfer_fill (π.evaluate s.t) Y (π.sectionAt H n s.t) u).value l z) :=
  Wall.Tuples.linear_transfer (ω:=π.evaluate s.t) (σ:=π.sectionAt H n s.t)
    (s.flow_graph π) (s.log_graph π) d f e g

end HaefligerThurston.Fourier.Schedule
