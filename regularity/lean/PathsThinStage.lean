import PathsThinInduction
import PlaceInitialResult

/-! Reuse the original prescribed stage on a numbered tail after
increasing the first weight. The initial chart, exponent and
zero-address placement keep their original formulas. -/

noncomputable section
namespace HaefligerThurston.Paths.Array
open ThinArray AffinePlot Filter Set
open Placement.Linear Placement.Linear.Model
open scoped Classical

variable {I J D P : Type} {a : Weight I} {b : Weight J} {n p : ℕ}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
open Placement.Linear.Initial (Stage weightInclusion)
open Assembly.Rates (Dominates)

variable {α β γ : Weight ℕ} (t : Stage α β γ) (N : ℕ) (w : Weight ℕ)
  (h : ∀ i, α.val (i+N) ≤ w.val i)
  (d : Dominates (fun i => (t.level (i+N):ℝ)) w.val)

def stage : Stage w (tail β N) (tail γ N) where
  scales := {
    L := t.scales.L.pull (shift N) (shift N).injective.tendsto_cofinite
    D := fun i => t.scales.D (i+N)
    floor i := t.scales.floor (i+N)
    cap i := (t.scales.cap _).trans (h i)
    fast M a := (shift N).injective.tendsto_cofinite.eventually (t.scales.fast M a) }
  level i := t.level (i+N)
  positive _ := t.positive _
  fast := d
  width i := t.width (i+N)

lemma stage_level (i : ℕ) : (stage t N w h d).level i=t.level (i+N) := rfl
lemma stage_L (i : ℕ) : (stage t N w h d).scales.L.val i=t.scales.L.val (i+N) := rfl
lemma stage_D (i : ℕ) : (stage t N w h d).scales.D i=t.scales.D (i+N) := rfl
lemma stage_total (i : ℕ) : (stage t N w h d).scales.total i=t.scales.total (i+N) := rfl

lemma stage_chart (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (i : ℕ) :
    (stage t N w h d).chart D P i = t.chart D P (i+N) := rfl

def restricted (x : (family γ (ℝ × D) P).complex.cycles p) :=
  (restrict γ (ℝ × D) P N).chain.cyc p x

def initial (x : (family γ (ℝ × D) P).complex.cycles p) :=
  (stage t N w h d).cycle (restricted N x)

lemma initial_at (x : (family γ (ℝ × D) P).complex.cycles p) (i : ℕ) :
    (initial t N w h d x).val i =
      (linearMap (t.chart D P (i+N))).linear ((slots γ (ℝ × D) P).eval x.val (i+N)) := by
  let T := stage t N w h d
  refine (T.input_formula (restricted N x).val i).trans ?_
  exact congrArg (linearMap (T.chart D P i)).linear (restrict_slot γ N x.val i)

end HaefligerThurston.Paths.Array
