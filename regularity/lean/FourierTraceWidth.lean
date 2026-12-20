import FourierTraceLaunch
/-!
# The adjacent visible widths and the diagram price use the same log levels
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Paired Wall.Tuples.Tensor
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
  {a : Bootstrap.Seed t (Round.Frame ι)} {i j r : ℕ} {g : Lifts ι}

namespace Trace
variable {Q : Round.Plan ι t} {q : Row J} (u : Trace Q J)

open Assembly.Rates

lemma width (q : Row J) : log ((u.frame q).width+2:ℝ) ≤ Q.W₀ * u.family.width q := by
  have e := ((u.path q.1).live q.2).width
  have h : log (2+((u.frame q).width:ℝ))/Q.W₀ ≤ u.family.width q :=
    (le_max_right _ _).trans e
  rw [add_comm,mul_comm]
  exact (div_le_iff₀ Q.globalPos).mp h

lemma expense_width (q : Row J) : u.family.width q ≤ expense u.family q :=
  (le_add_of_nonneg_left (log_nonneg (by linarith [u.family.pos q] : 1≤2+u.family.T q))).trans
    (le_add_of_nonneg_right ((u.family.X q.1).h_nn q.2))

lemma combined (q : Row J) :
    log ((Diagram.bound u q:ℝ)+2) ≤ Q.W₀*(expense u.family q+expense u.family (succ q)) := by
  have a (q : Row J) := (u.width q).trans
    (mul_le_mul_of_nonneg_left (u.expense_width q) Q.globalPos.le)
  rw [Diagram.bound]
  rcases le_total (u.frame q).width (u.frame (succ q)).width with e|e
  · rw [max_eq_right e]
    exact (a _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (expense_nn _ _)) Q.globalPos.le)
  · rw [max_eq_left e]
    exact (a _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (expense_nn _ _)) Q.globalPos.le)

lemma length_cost (L : Levels u.family) (r : ℕ) :
    Assembly.Rates.Cost L.weight.val (fun q => ((Diagram.bound u q:ℝ)+2)^r) := by
  obtain ⟨C,hC,e⟩ := L.slack
  have hw := Q.globalPos
  have hk := t.κpos
  refine ⟨exp ((r:ℝ)*Q.W₀*(2*C)),(r:ℝ)*Q.W₀*(1+4*t.κ),(exp_pos _).le,by positivity,?_⟩
  intro q
  have h : expense u.family q + expense u.family (succ q) ≤
      2*C + (1+4*t.κ)*(L.ρ q:ℝ) := by
    change expense u.family q+expense u.family (succ q) ≤ 2*C + (1+4*t.κ)*L.weight.val q
    have hq : L.weight.val (succ q) ≤ 4*t.κ*L.weight.val q := L.upper q
    linarith [e q,e (succ q)]
  rw [←exp_add,←log_le_iff_le_exp (by positivity),log_pow]
  have w := (u.combined q).trans (mul_le_mul_of_nonneg_left h hw.le)
  change (r:ℝ)*_ ≤ _ + _ * (L.ρ q:ℝ)
  linarith [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) r)]

theorem cost (L : Levels u.family) :
    Assembly.Rates.Cost L.weight.val (fun q => (Gauge.cost u q:ℝ)) := by
  simp only [Gauge.cost,Wall.Tuples.allowance,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
  exact u.length_cost L _

end Trace

end HaefligerThurston.Fourier.Tower
