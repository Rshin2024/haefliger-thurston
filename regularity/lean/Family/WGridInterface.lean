import Family.WBase

noncomputable section
namespace HTFamily
open Equiv Metric MeasureTheory Filter
open scoped Topology ContDiff

variable {d n : ℕ}

def FitPair (x : E d) (r δ : ℝ) (f g : D d) : Prop :=
  Critical.Small (d+1) (‖x‖+r) δ f ∧ Critical.Small (d+1) (‖x‖+r) δ g ∧
  Critical.Shift.Supported (closedBall x r) f ∧
  Critical.Shift.Supported (closedBall x r) g ∧
  ∀ y, f y = y ∨ g y = y

structure GridData (x : E d) (r β a L : ℝ) (G : Grid d n) : Prop where
  amp : G.amp = a
  reg : ∀ i, ContDiff ℝ 1 (G.bump i)
  le : ∀ i y, |G.bump i y| ≤ 1
  deriv : ∀ i y, ‖fderiv ℝ (G.bump i) y‖ ≤ L * wh n ^ 8
  sep : Pairwise (fun i j => Disjoint (tsupport (G.bump i)) (tsupport (G.bump j)))
  outer : ∀ i, tsupport (G.bump i) ⊆ closedBall (G.center i) (L * (wh n ^ 8)⁻¹)
  inner : ∀ i y, dist y (G.center i) < β * (wh n ^ 8)⁻¹ → G.bump i y = 1
  loc : ∀ i, tsupport (G.bump i) ⊆ closedBall x r

structure GridOK (x : E d) (r δ β ε a L : ℝ) (G : Grid d n) : Prop
    extends GridData x r β a L G where
  realize : ∀ z : Cell d n → Tone d, (∀ i, Valid n (z i)) →
    ∃ f g : D d, FitPair x r δ f g ∧ ctrl L f ∧ ctrl L g ∧
     (∀ y, ‖form f y - G.tensor z 0 1 y‖ ≤ ε) ∧
      ∀ y, ‖form g y - G.tensor z 1 1 y‖ ≤ ε

def GridExists (d : ℕ) : Prop :=
  ∀ (x : E d) (r δ : ℝ), 0 < r → 0 < δ →
    ∃ β a L : ℝ, 0 < β ∧ 0 < a ∧ 1 ≤ L ∧
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∃ G : Grid d n, GridOK x r δ β ε a L G

end HTFamily

