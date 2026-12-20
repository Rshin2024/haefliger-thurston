import Orbit.WBase

noncomputable section
namespace HTOrbit
open Equiv Metric MeasureTheory Filter
open scoped Topology ContDiff

variable {d : Shape} {n : ℕ}

def Fits (x : E d) (r δ : ℝ) (f : Fin d.p → D d) : Prop :=
  (∀ i, Critical.Small (d.d+1) (‖x‖+r) δ (f i) ∧
    Critical.Shift.Supported (closedBall x r) (f i)) ∧
  ∀ i j, i ≠ j → ∀ y, f i y = y ∨ f j y = y

structure GridData (x : E d) (r β a L : ℝ) (G : Grid d n) : Prop where
  amp : G.amp = a
  reg : ∀ i, ContDiff ℝ 1 (G.bump i)
  nonneg : ∀ i y, 0 ≤ G.bump i y
  le : ∀ i y, |G.bump i y| ≤ 1
  deriv : ∀ i y, ‖fderiv ℝ (G.bump i) y‖ ≤ L * wh n ^ 8
  sep : Pairwise (fun i j => Disjoint (tsupport (G.bump i)) (tsupport (G.bump j)))
  outer : ∀ i, tsupport (G.bump i) ⊆ closedBall (G.center i) (L * (wh n ^ 8)⁻¹)
  inner : ∀ i y, dist y (G.center i) < β * (wh n ^ 8)⁻¹ → G.bump i y = 1
  loc : ∀ i, tsupport (G.bump i) ⊆ closedBall x r

structure GridOK (x : E d) (r δ β ε a L : ℝ) (G : Grid d n) : Prop
    extends GridData x r β a L G where
  mass : β ≤ ∫ y, max 0 (2*G.total y-1) * (G.total y)^2
  realize : ∀ z : Cell d n → Tone d, (∀ i, Valid n (z i)) →
    ∃ f : Fin d.p → D d, Fits x r δ f ∧ (∀ i, ctrl L (f i)) ∧
      ∀ i y, ‖form (f i) y - G.tensor z i 1 y‖ ≤ ε

def GridExists (d : Shape) : Prop :=
  ∀ (x : E d) (r δ : ℝ), 0 < r → 0 < δ →
    ∃ β a L : ℝ, 0 < β ∧ 0 < a ∧ 1 ≤ L ∧
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∃ G : Grid d n, GridOK x r δ β ε a L G

end HTOrbit



