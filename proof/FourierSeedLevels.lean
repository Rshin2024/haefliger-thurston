import FourierSeedDiagonal
/-!
# The prescribed first integer levels and a common smooth witness
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Seed
open Finsupp hiding some
open Wall Wall.Tuples.Tensor Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Paired
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open scoped Classical
variable {ι : Type} [Fintype ι] {k n d p m r L : ℕ}
    {U : Set (Lifts ι)} {x : Normal (Actual ι)} {y : Col Unit (Actual ι)}
    {T δ : ℝ}

open Filter Real Bootstrap.Diagonal
open scoped Topology
variable [DecidableEq ι] [Nonempty ι] {Z : Prefix.Phase.Frame ι} {v : Pass.Solution Z}
    {b : ℕ→ℕ} {z : ℕ→Normal (Actual ι)} {f : ℕ→Set (Lifts ι)} {cap : ℕ}

namespace Series
variable (u : Series v b z m)

lemma diverges : Tendsto (fun j => (u.entry j).seed.T₀) cofinite atTop := by
  rw [Nat.cofinite_eq_atTop]
  simp_rw [(u.entry _).time]
  exact times u.large

lemma data : Problem.InitialData (fun j => (u.entry j).seed) where
  proper T := by simpa only [not_not] using eventually_cofinite.mp (show ∀ᶠ j in cofinite, ¬(u.entry j).seed.T₀≤T by
    filter_upwards [u.diverges.eventually (eventually_gt_atTop T)] with _ h using h.not_ge)
  orders r _ := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [(order_growth v.parameters u.unbounded).eventually_ge_atTop r] with j hj
    obtain ⟨a,b,_⟩ := (u.trial j).through r hj
    refine ⟨?_,?_,?_⟩
    · rw [(u.entry j).cap_eq];exact hj.trans (u.trial _).cap
    · rw [u.start j];exact a.trans
        (one_le_exp_iff.mpr (mul_nonneg v.parameters.Bpos.le
          ((by norm_num : (0:ℝ)≤2).trans (u.entry j).seed.large)))
    · rw [(u.entry j).costs,(u.entry j).time];exact b
  width := by
    simp_rw [u.width]
    exact u.diverges.const_div_atTop _

def trace : Trace v.plan ℕ where
  seed j := (u.entry j).seed
  path j := (u.entry j).run
  start j := (u.entry j).start.start
  positive j r := by rw [(u.entry j).costs];exact Pass.cost_one _ _
  initial := u.data

theorem chart : Gauge.Charted u.trace (Diagram.diagramRate v.plan.p) :=
  fun j => u.charted j ()

theorem verified : Gauge.Verified u.trace := Gauge.verify u.chart

theorem telescope (j : ℕ) : Diagram.BoundsInLimit (u.trace.path j) (z j) :=
  Diagram.telescope (u.entry j)

theorem empty : u.trace.Empty := by
  intro j
  obtain ⟨y,he,_⟩ := (u.entry j).initial
  change ∀ i, (u.entry j).seed.start.payload.axes i=∅
  rw [he]
  exact fun _ => rfl

lemma compatible (j : ℕ) :
    Matches u.trace.family.X b u.norms (Pass.cost v.plan) u.k (load v m) j := by
  let R := (u.entry j).run
  have h : R.tower.T 0 = Bootstrap.Diagonal.time b j (u.k j) :=
    R.first.trans (u.entry j).time
  exact ⟨h,by
    change (R.stage 0).M = _
    rw [R.start,u.start],(u.entry j).costs,by
    change ⌊R.tower.T 0⌋₊ ≤ (u.entry j).seed.cap₀+0
    rw [h,(u.entry j).cap_eq];exact le_rfl,by
    change (R.stage 0).w ≤ _
    rw [R.start,u.width]⟩

theorem levels : ∃ L : Levels u.trace.family,
    ∀ᶠ j in atTop, L.ρ (Tower.start j) = b j := by
  obtain ⟨e,_⟩ := schedule_of_trials u.unbounded (Eventually.of_forall u.trial)
    (Eventually.of_forall u.compatible)
  apply Tower.simultaneous e (growth v.plan) (ratio_growth u.unbounded) u.pos
  exact fun j => (u.compatible j).scale.symm

end Series

end HaefligerThurston.Fourier.Tower.Seed
