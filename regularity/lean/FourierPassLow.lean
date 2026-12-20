import FourierPassTransition
/-!
# All spatial input orders are available on the current clock
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Pass
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] {q p n i j k l s m P Q L d r r₀ : ℕ}
  {b : Phase.Frame ι} {T t H A B C ε δ : ℝ} {g h : Lifts ι}
  {f : Torus.Field ι} {M K : ℕ→ℝ}

open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Tensor
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Paired
open scoped Classical
variable [DecidableEq ι] [Nonempty ι] {α : Bootstrap.Parameters}
  {Q₀ : Round.Plan ι α}
  {seed : Bootstrap.Seed α (Round.Frame ι)} {st : Bootstrap.Stage (Round.Frame ι)}
  {S : TorusJets.Schedule b Q₀.d} {u : Route S Q₀.precision}

def allowance (st : Bootstrap.Stage (Round.Frame ι)) := fun r => 1+st.M r

omit [DecidableEq ι] [Nonempty ι] in
lemma allowance_ge (st : Bootstrap.Stage (Round.Frame ι)) (r : ℕ) : 1 ≤ allowance st r :=
  le_add_of_nonneg_right (st.nn r)

def now (seed : Bootstrap.Seed α (Round.Frame ι)) (m : ℕ) := exp (-time seed m)

omit [DecidableEq ι] [Nonempty ι] in
lemma now_pos (seed : Bootstrap.Seed α (Round.Frame ι)) (m : ℕ) : 0<now seed m := exp_pos _

omit [DecidableEq ι] [Nonempty ι] in
lemma now_mono (seed : Bootstrap.Seed α (Round.Frame ι)) : Antitone (now seed) :=
  fun _ _ h => exp_le_exp.mpr (neg_le_neg (time_mono _ h))

omit [DecidableEq ι] [Nonempty ι] in
lemma now_le (seed : Bootstrap.Seed α (Round.Frame ι)) (m : ℕ) :
    now seed m ≤ exp (-seed.T₀) := by
  rw [←time_start seed];exact now_mono seed (Nat.zero_le m)

omit [DecidableEq ι] [Nonempty ι] in
lemma through_time (seed : Bootstrap.Seed α (Round.Frame ι)) (m : ℕ)
    (e : (k:ℝ) ≤ C) :
    exp (-C*time seed m) ≤ now seed m^k := by
  rw [now,←exp_nat_mul,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right e (time_pos seed m).le]

structure Fits (u : Route S Q₀.precision) : Prop where
  levels : u.ceiling≤Q₀.h
  exponent : (base S Q₀.d:ℝ) ≤ Q₀.β
  margin : Q₀.θ≤1

namespace Fits
variable (w : Fits u) (start : Q₀.Start seed) (hz : m=0 → st=seed.start)
  (v : Q₀.live seed m st) (ok : (seed.view st).Ready m)

include hz v ok in
lemma high {f : Lifts ι} (hf : f∈st.payload.actors ∪ st.payload.small) :
    torusGauge f (α.r₀-1+1) ≤ exp (α.B * time seed m) := by
  have e := ok.base.2.2.1
  rw [view_M hz] at e
  rw [Nat.sub_add_cancel (by have := α.orderLarge;omega : 1≤α.r₀)]
  exact (v.high f hf _ le_rfl).trans e

include w start hz v ok

lemma actor {f : Lifts ι} (hf : f∈st.payload.actors) (e : r≤u.ceiling) :
    torusGauge f r ≤ (now seed m)⁻¹ := by
  have old := v.chart start.budget _ hf
  have h₀ : torusGauge f 1 ≤ exp (-(0:ℝ)*time seed m) := by
    rw [neg_zero,zero_mul,exp_zero]
    exact old.trans ((Mix.threshold_le _ _).trans (by norm_num))
  have h := high hz v ok (Or.inl hf)
  have he : -Q₀.θ<0 := by linarith [Q₀.budget.radius,α.εpos]
  have hu : seed.T₀ ≤ time seed m :=
    (time_start seed).symm.le.trans (time_mono _ (Nat.zero_le _))
  have q := all_lower he (time_pos seed m).le Q₀.budget.old
    (start.early.old.mono he hu) h₀ h r (e.trans (w.levels.trans (Nat.le_succ _)))
  rw [neg_neg] at q
  apply q.trans
  rw [now,exp_neg,inv_inv,exp_le_exp]
  exact mul_le_of_le_one_left (time_pos _ _).le w.margin

lemma motion {f : Lifts ι} (hf : f∈st.payload.small) (e : r≤u.ceiling) :
    torusGauge f r ≤ now seed m^base S Q₀.d := by
  have h := high hz v ok (Or.inr hf)
  have hu : seed.T₀ ≤ time seed m :=
    (time_start seed).symm.le.trans (time_mono _ (Nat.zero_le _))
  have q := all_lower Q₀.budget.margin (time_pos seed m).le Q₀.budget.incoming
    (start.early.fine.mono Q₀.budget.margin hu) (v.small f hf) h r
    (e.trans (w.levels.trans (Nat.le_succ _)))
  exact q.trans (through_time _ _ w.exponent)

end Fits

end HaefligerThurston.Fourier.Tower.Pass
