import FinishWeight

/-! Identify each actual root term with the initial comparison
cycle in its unaltered Euclidean coordinate system. -/
noncomputable section
namespace HaefligerThurston.Finish
open Fourier Fourier.Tower Paths
open Smooth ThinArray
open Placement.Linear (slots family ordinary linearMap axis evaluate Below Relabel)
open Placement.Linear.Initial (homothety Stage)
open scoped Classical Diagram
variable {ι D H : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q ℕ}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a ℕ)
  {α β γ : Weight ℕ} (T : Stage α β γ)
  (e : ((ℝ × D) × H) ≃L[ℝ] Space ι)

open Paths.Array (shift stage initial)
open Assembly.Rates (Dominates)
variable (N : ℕ) (c : ∀ i, L.ρ (Tower.start (B.outer i))=T.level (i+N))

variable (x : (family γ (ℝ × D) H).complex.cycles (n+1))

def startValue :=
  initial T N (scale B T N c).rootWeight (stronger B T N c) (faster B T N c) x

def Matches (B : Batch τ L t R m a ℕ) (T : Stage α β γ) (e : ((ℝ × D) × H) ≃L[ℝ] Space ι)
    (N : ℕ) (x : (family γ (ℝ × D) H).complex.cycles (n+1)) :=
  ∀ i, B.compressedSeed (B.root i) =
    Root.readAt (homothety (Space ι) (-T.height (i+N)))
      ((linearMap (Root.expand e γ (i+N))).linear ((slots γ (ℝ × D) H).eval x.val (i+N)))

set_option maxHeartbeats 800000 in
lemma start_match (k : Matches B T e N x) :
    (scale B T N c).Represents (reference e) (startValue B T N c x) := by
  intro i
  have a := expansion_formula T e (i+N) ((slots γ (ℝ × D) H).eval x.val (i+N))
  refine (k i).trans (a.trans ?_)
  have w : (startValue B T N c x).val i = (linearMap (T.chart D H (i+N))).linear
      ((slots γ (ℝ × D) H).eval x.val (i+N)) :=
    Paths.Array.initial_at T N _ (stronger B T N c) (faster B T N c) x i
  unfold Root.identified
  rw [w]

end HaefligerThurston.Finish
