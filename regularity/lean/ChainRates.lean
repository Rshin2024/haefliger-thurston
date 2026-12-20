import ChainBaseChains
import FourierLightPrice

/-! A calculus of local costs on a whole family of towers.
Only the nonnegative stage variable is shifted. -/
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

def Priced (l : Levels τ.family) (f : J → ℕ → ℕ) :=
  Cost l.weight.val (fun q => (f q.1 q.2 : ℝ))

namespace Priced

lemma const (l : Levels τ.family) (k : ℕ) : Priced l (fun _ _ => k) :=
  Cost.constant _ _ (Nat.cast_nonneg k)

lemma add (a : Priced l f) (e : Priced l g) : Priced l (fun i j => f i j + g i j) := by
  unfold Priced at *
  simp only [Nat.cast_add]
  exact a.add e (fun i => (l.weight.positive i).le)

lemma mul (a : Priced l f) (e : Priced l g) : Priced l (fun i j => f i j * g i j) := by
  unfold Priced at *
  simp only [Nat.cast_mul]
  exact a.mul e (fun _ => Nat.cast_nonneg _)

lemma pow (a : Priced l f) (k : ℕ) : Priced l (fun i j => (f i j)^k) := by
  induction k with
  | zero => simp only [pow_zero];exact const _ _
  | succ k ih => simp only [pow_succ];exact ih.mul a

lemma later (a : Priced l f) (k : ℕ) : Priced l (fun i j => f i (j+k)) :=
  Light.later_cost l (P:=fun q => f q.1 q.2) a k

lemma smaller (a : Priced l f) (u : ∀ i j, g i j ≤ f i j) : Priced l g :=
  Cost.smaller a (fun _ => Nat.cast_le.mpr (u _ _))

lemma stages (l : Levels τ.family) : Priced l (fun _ n => n+1) := by
  have e (i : J) (n : ℕ) : n+1 ≤ l.ρ (i,n) := by
    induction n with
    | zero => exact l.pos _
    | succ n ih =>
      have a : (l.ρ (i,n):ℝ) < l.ρ (i,n+1) :=
        lt_of_lt_of_le (lt_mul_of_one_lt_left (l.positive _) (by linarith [growth Q] : 1<b.κ/4))
          (l.lower (i,n))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (Nat.cast_lt.mp a))
  refine ⟨1,1,zero_le_one,zero_le_one,fun q => ?_⟩
  rw [one_mul,one_mul]
  exact (Nat.cast_le.mpr (e _ _)).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

end Priced
end HaefligerThurston.Localize
