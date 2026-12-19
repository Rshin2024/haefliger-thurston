import SheetControl

/-! Bounded-price stages remain of bounded price after the entire
ordered sheet construction. -/
noncomputable section
namespace HaefligerThurston.Localize
open Sheets
open Smooth Fourier Fourier.Tower Fourier.Tower.Round Wall
open Refinement Refinement.Tuples Finsupp Telescope
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n m k p t a r : ℕ} {b : Bootstrap.Parameters} {Q : Plan ι b} {τ : Trace Q J} {ν : J}
    {D : Gate ι Q.d t} {V : Set (Space ι)}

open Assembly.Rates
variable {l : Levels τ.family} {f g : J → ℕ → ℕ}


namespace Priced
variable {M : J → ℕ}

lemma vertical_fee (v : Priced l f) (p : ℕ) :
    Priced l (fun i n => vPrice p (f i n)) :=
  (const l (p+2)).add (v.mul (const _ _))

lemma first_fee (v : Priced l f) (w : Priced l g)
    (a : Priced l (fun i _ => M i)) (p k : ℕ) :
    Priced l (fun i => Sheets.fee p k (M i) (f i) (g i)) := by
  have y := (v.later 1).mul (const l (2*2^(p+1)))
  exact y.add ((y.mul (((w.later (2*k)).later 1).vertical_fee p)).add a)

lemma next_fee (v : Priced l f) (w : Priced l g) (p k : ℕ) :
    Priced l (fun i => payment ι p k (g i) (f i)) := by
  have x := (v.later 1).mul (const l (coneCost ι p))
  exact ((v.later 1).add x).add (x.mul (((w.later (2*k)).later 1).vertical_fee p))

lemma iterate_fee (v : Priced l f) (w : Priced l g) (p k n : ℕ) :
    Priced l (fun i => iterPrice ι p k (g i) (f i) n) := by
  induction n with
  | zero => exact v
  | succ n ih => exact ih.next_fee w _ _

lemma sheets_fee (v : Priced l f) (w : Priced l g)
    (a : Priced l (fun i _ => M i)) (p k : ℕ) :
    Priced l (fun i => finalPrice ι p k (M i) (g i) (f i)) :=
  (v.first_fee w a p k).iterate_fee w p (k+2) (p+1)

end Priced
end HaefligerThurston.Localize
