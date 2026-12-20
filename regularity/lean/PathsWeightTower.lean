import PathsWeightPrice
import SheetPrice
import AdjustLaunch

/-!
# Repricing the actual tower at the slower weight

All prices are the ones used in the matrix constructions. The
estimates below start from the raw diagram price at the intermediate
weight, so an earlier coarse upper estimate is never reused at a
smaller scale.
-/

noncomputable section
namespace HaefligerThurston.Paths.Subcost
open Fourier Fourier.Tower Localize Sheets
open scoped Classical

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {f g : J → ℕ → ℕ} {M : J → ℕ}

lemma cumulative (a : Subcost L f) :
    Subcost L (fun i n => ∑ j ∈ Finset.range (n+1), f i j) := by
  apply ((stages L).mul a.ceiling).smaller
  intro i n
  let k := Light.ceiling (fun q => f q.1 q.2) (i,n)
  calc
    _ ≤ ∑ _j ∈ Finset.range (n+1), k := by
      exact Finset.sum_le_sum fun j hj => Finset.le_sup (f:=f i) hj
    _ = _ := by rw [Finset.sum_const,Finset.card_range,smul_eq_mul]

theorem total (L : Tower.Levels τ.family) : Subcost L (totalPrice τ) :=
  (((const L 1).add (gauge L)).add ((gauge L).later 1)).cumulative

lemma fee (a : Subcost L f) (p : ℕ) : Subcost L (fun i j => Localize.fee p (f i j)) :=
  (const L (fixedFee p)).add (a.mul (const _ (2^(p+2))))

lemma cut (a : Subcost L f) (p : ℕ) :
    Subcost L (fun i j => Cut.charge (Graph.Cuts p) p (f i j)) := by
  have d := ((const L (p+2)).add a).add a
  have u := a.add ((const L (Fintype.card (Graph.Cuts p))).mul a)
  exact (((const L 1).add (((const L 1).add (u.mul d)).add (d.mul u))).add u).pow (Cut.passes p)

theorem rows (a : Subcost L f) (p k : ℕ) : Subcost L (fun i => rowCost p (f i) k) := by
  induction k with
  | zero => exact a
  | succ k ih => exact (const L (p+3)).add ih

theorem widths (a : Subcost L f) (e : Subcost L (fun i _ => M i)) (p k : ℕ) :
    Subcost L (fun i => Localize.width p (M i) (f i) k) := by
  induction k with
  | zero => exact a
  | succ k ih =>
    exact ((ih.later (Cut.Division.radius p 1)).add e).mul
      (((((a.rows p k).later (Cut.steps p)).later (2*(k*Cut.steps p))).later
        (Cut.Division.radius p 1)).fee p |>.cut p)

lemma vertical_fee (a : Subcost L f) (p : ℕ) : Subcost L (fun i n => vPrice p (f i n)) :=
  (const L (p+2)).add (a.mul (const _ _))

lemma first_fee (a : Subcost L f) (w : Subcost L g) (e : Subcost L (fun i _ => M i)) (p k : ℕ) :
    Subcost L (fun i => Sheets.fee p k (M i) (f i) (g i)) := by
  have y := (a.later 1).mul (const L (2*2^(p+1)))
  exact y.add ((y.mul (((w.later (2*k)).later 1).vertical_fee p)).add e)

lemma next_fee (a : Subcost L f) (w : Subcost L g) (p k : ℕ) :
    Subcost L (fun i => payment ι p k (g i) (f i)) := by
  have x := (a.later 1).mul (const L (coneCost ι p))
  exact ((a.later 1).add x).add (x.mul (((w.later (2*k)).later 1).vertical_fee p))

lemma iterate_fee (a : Subcost L f) (w : Subcost L g) (p k n : ℕ) :
    Subcost L (fun i => iterPrice ι p k (g i) (f i) n) := by
  induction n with
  | zero => exact a
  | succ n ih => exact ih.next_fee w _ _

lemma sheets (a : Subcost L f) (w : Subcost L g) (e : Subcost L (fun i _ => M i)) (p k : ℕ) :
    Subcost L (fun i => finalPrice ι p k (M i) (g i) (f i)) :=
  (a.first_fee w e p k).iterate_fee w p (k+2) (p+1)

lemma adjust (a : Subcost L f) (w : Subcost L g) (p m : ℕ) :
    Subcost L (fun i => Adjust.cost p m (g i) (f i)) := by
  have s : Subcost L (fun i => Adjust.sumWidth (f i)) := a.cumulative.later 1
  have t := s.mul (const L 2)
  exact (a.later 1).mul (s.add (w.mul (((t.mul (const L m)).add t).mul (const L _))))

end HaefligerThurston.Paths.Subcost
