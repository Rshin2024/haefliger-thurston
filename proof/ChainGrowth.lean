import ChainPrices

/-! Closed recurrence for the prices of iterated cuts, independent
of all chart choices. -/
noncomputable section
namespace HaefligerThurston.Localize
open Smooth Fourier Fourier.Tower Fourier.Tower.Round Wall
open Refinement Refinement.Tuples Finsupp Telescope
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n m k p t a r : ℕ} {b : Bootstrap.Parameters} {Q : Plan ι b} {τ : Trace Q J} {ν : J}
    {D : Gate ι Q.d t} {V : Set (Space ι)}

open Assembly.Rates
variable {l : Levels τ.family} {f g : J → ℕ → ℕ}

def rowCost (p : ℕ) (f : ℕ→ℕ) : ℕ → ℕ → ℕ
  | 0 => f
  | j+1 => fun m => p+3 + rowCost p f j m

def width (p u : ℕ) (f : ℕ→ℕ) : ℕ → ℕ → ℕ
  | 0 => f
  | j+1 => fun m =>
    (width p u f j (look p m)+u) * Cut.charge (Graph.Cuts p) p
      (fee p (rowCost p f j (cap p (j * Cut.steps p) m + Cut.steps p)))

namespace Control
variable {Y : DiagramFilling (acting ι) p} {A : Gate ι p t}
    (C : Control A Y)

lemma series_price (u : List ι) :
    (C.series u).price = rowCost p C.price u.length := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.length_cons,rowCost,←ih]
    rfl

lemma sum_price (u : List ι) (m : ℕ) :
    C.totalCost m C.price u = width p m C.price u.length := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [totalCost,List.length_cons,width,←ih,←C.series_price u]
    rfl

end Control

namespace Priced

theorem rows (w : Priced l f) (p k : ℕ) :
    Priced l (fun i => rowCost p (f i) k) := by
  induction k with
  | zero => exact w
  | succ k ih => exact (const l (p+3)).add ih

theorem widths {M : J → ℕ} (w : Priced l f) (e : Priced l (fun i _ => M i)) (p k : ℕ) :
    Priced l (fun i => width p (M i) (f i) k) := by
  induction k with
  | zero => exact w
  | succ k ih => exact update ih (rows w p k) e p (k*Cut.steps p)

end Priced
end HaefligerThurston.Localize
