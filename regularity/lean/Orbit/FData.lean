import Orbit.FBase
import Orbit.WBase

noncomputable section
namespace HTOrbit.F
open Metric Filter
open scoped Topology ContDiff
variable {d : Shape} {n : ℕ}

structure Cells (G : Grid d n) (x : E d) (r β B : ℝ) : Prop where
  sep : Pairwise (fun i j => Disjoint
    (closedBall (G.center i) (2 * β / wh n ^ 8))
    (closedBall (G.center j) (2 * β / wh n ^ 8)))
  subset : ∀ i, closedBall (G.center i) (2 * β / wh n ^ 8) ⊆ closedBall x r
  reg : ∀ i, ContDiff ℝ ∞ (G.bump i)
  nonneg : ∀ i y, 0 ≤ G.bump i y
  le : ∀ i y, |G.bump i y| ≤ 1
  out : ∀ i y, y ∉ closedBall (G.center i) (2 * β / wh n ^ 8) → G.bump i y = 0
  core : ∀ i y, y ∈ closedBall (G.center i) (β / wh n ^ 8) → G.bump i y = 1
  jets : ∀ i (m : ℕ), m ≤ d.d+1 → ∀ y, ‖iteratedFDeriv ℝ m (G.bump i) y‖ ≤ B*(wh n ^ 8)^m

def vector (G : Grid d n) (z : Cell d n → Tone d) (i : Fin d.p) (x : E d) : E d :=
  ∑ j, if i = (z j).color then
    atom G.amp (G.bump j) (z j).θ (z j).ρ (z j).phase x • (z j).θ else 0

def target (G : Grid d n) (z : Cell d n → Tone d) (j : Cell d n)
    (y : E d) (l : Ind d) : ℝ :=
  G.amp * G.bump j y * oscill (z j).θ (z j).ρ (z j).phase y * power (z j).θ l

end HTOrbit.F

