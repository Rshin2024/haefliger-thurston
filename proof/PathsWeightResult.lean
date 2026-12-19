import PathsWeightProfile
import AdjustOutput

/-!
# All position stages fit one common slower weight

These are the numerical row and column bounds of the corrected
diagram, followed by the actual subdivision and position costs.
The same estimate applies when the objects change with the outer
index. The frequency estimate uses the same weight.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Fourier Fourier.Tower Localize Sheets Assembly.Rates Real
open scoped Classical Diagram

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {f g : J → ℕ → ℕ}

def barCost (p F : ℕ) (rho row col : ℕ → ℕ) (n : ℕ) :=
  levelPrice p (col (n+1+1*p)) (row (n+2*(1*p))) (rho (n+4*(1*p))) F

namespace Subcost

lemma path (a : Subcost L f) (w : Subcost L g) (n F : ℕ) :
    Subcost L (fun i => barCost n F (fun j => L.ρ (i,j)) (f i) (g i)) := by
  have c := ((w.later (1*n)).later 1).mul ((a.later (2*(1*n))).pow n)
  have y := ((levels L).later (4*(1*n))).add (const L 2)
  have z := (const L 1).add (y.mul (const L (n+1)))
  exact c.mul ((((const L (n+1)).mul z).pow (n+1)).mul (const L _))

lemma positions (a : Subcost L f) (p m : ℕ) :
    Subcost L (fun i => Launch.allowance ι p m (f i)) :=
  a.polynomial ((Launch.profile ι p).stage_poly _ _)

end Subcost

namespace Count
variable (τ : Trace Q J)

def before (L : Tower.Levels τ.family) (m a : ℕ) (ν : J) :=
  barCost (Q.d+1) (Manual.price ι Q.d) (fun i => L.ρ (ν,i))
    (fun i => Adjust.rowPrice τ ν i+1) (Launch.column Q.d (Adjust.price τ ν m a))
def total (L : Tower.Levels τ.family) (m a : ℕ) (ν : J) :=
  Launch.allowance ι Q.d m (before τ L m a ν)

variable (L : Tower.Levels τ.family)

lemma rows_price : Subcost L (Adjust.rowPrice τ) :=
  (Subcost.const L _).add ((Subcost.total L).rows _ _)

lemma column_price (m a : ℕ) : Subcost L (fun i => Adjust.price τ i m a) := by
  have e := ((Subcost.total L).widths (Subcost.const L m) Q.d (Fintype.card ι)).sheets
    ((Subcost.total L).rows Q.d (Fintype.card ι)) (Subcost.const L m) Q.d (actions ι Q.d)
  exact e.adjust (rows_price τ L) _ _

lemma before_price (m a : ℕ) : Subcost L (before τ L m a) :=
  ((rows_price τ L).add (Subcost.const L 1)).path
    ((column_price τ L m a).mul (Subcost.const L _)) _ _

theorem total_price (m a : ℕ) : Subcost L (total τ L m a) :=
  (before_price τ L m a).positions _ _

lemma height_price (h : τ.Empty) :
    ∃ K : Row J → ℝ, Cost (Weight.val L) K ∧
      ∀ q j, ∀ i∈(τ.frame q).axes j, ‖i‖ ≤ K q := by
  let M := ((Q.n+2-1:ℕ):ℝ)
  refine ⟨fun q => M * exp (Weight.val L q),⟨M,1,by unfold M;positivity,zero_le_one,?_⟩,?_⟩
  · intro q;rw [one_mul]
  intro q j i hi
  obtain ⟨k,a,u⟩ := τ.assigned h q j hi
  have e := ((τ.expense_radius (q.1,k)).trans (Subcost.expense_bound L _)).trans
    (Weight.monotone L (growth Q) q.1 a.le)
  have hp : (0:ℝ)<τ.family.H (q.1,k) :=
    zero_lt_one.trans_le ((τ.family.X _).H_ge _)
  exact u.trans (mul_le_mul_of_nonneg_left ((log_le_iff_le_exp hp).mp e) (Nat.cast_nonneg _))

end Count
end HaefligerThurston.Paths
