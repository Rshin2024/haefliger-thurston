import ChainRates

/-! Prefixes, charges and repeated bounded translations preserve
the same exponential cost class. -/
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

namespace Priced

theorem total (l : Levels τ.family) : Priced l (totalPrice τ) := by
  have t : Priced l (fun i j => Light.price τ i (j+1)) := Light.price_cost τ l 1
  apply ((stages l).mul (((const l 1).add t).add t)).smaller
  intro i n
  rw [totalPrice]
  let v := Light.price τ i (n+1)
  calc
    _ ≤ ∑ _j ∈ Finset.range (n+1), (1+v+v) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := Finset.mem_range.mp hj
      exact Nat.add_le_add (Nat.add_le_add_left
        ((Light.below (Gauge.cost τ) (i,j)).trans (Light.price_mono τ i h.le)) _)
        ((Light.below (Gauge.cost τ) (i,j+1)).trans (Light.price_mono τ i h))
    _ = _ := by rw [Finset.sum_const,Finset.card_range,smul_eq_mul]

lemma fee (a : Priced l f) (p : ℕ) : Priced l (fun i j => Localize.fee p (f i j)) :=
  (const l (fixedFee p)).add (a.mul (const _ (2^(p+2))))

lemma cut (a : Priced l f) (p : ℕ) : Priced l (fun i j => Cut.charge (Graph.Cuts p) p (f i j)) := by
  have d := ((const l (p+2)).add a).add a
  have u := a.add ((const l (Fintype.card (Graph.Cuts p))).mul a)
  have q := ((const l 1).add (u.mul d)).add (d.mul u)
  exact (((const l 1).add q).add u).pow (Cut.passes p)

lemma update (a : Priced l f) (b : Priced l g) {u : J → ℕ} (e : Priced l (fun i _ => u i))
    (p t : ℕ) :
    Priced l (fun i j => (f i (look p j)+u i)*Cut.charge (Graph.Cuts p) p
      (Localize.fee p (g i (cap p t j+Cut.steps p)))) :=
  ((a.later (Cut.Division.radius p 1)).add e).mul
    ((((b.later (Cut.steps p)).later (2*t)).later (Cut.Division.radius p 1)).fee p |>.cut p)

end Priced
end HaefligerThurston.Localize
