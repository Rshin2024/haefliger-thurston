import ThinPlotSection
import ThinArraySelected

/-!
# From the smooth induction hypothesis to the slit tail comparison

The hypotheses here refer to the actual integral simplicial homology
of simultaneous plots. The conclusions are for the discrete marked
tail kernels in standard rectangular coordinates.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Tail Tail.Bar CategoryTheory.Limits

variable {I D P J : Type} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a : Weight I} {L : I → J → ℝ} {p n : ℕ}

def Lower (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [ProperSpace D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P] (p : ℕ) :=
  ∀ k : ℕ, 0 < k → k < p → IsZero ((simultaneous a D P).homology (ModuleCat.of ℤ ℤ) k)

theorem smooth_comparison (hL : ∀ i j, 1 ≤ L i j) (hp : 0 < p)
    (h : Lower a D ((J → ℝ) × P) p) (hn : n ≤ p) :
    Function.Bijective (Discrete.inclusion (Sheet.Compact a D P L) n) :=
  Sheet.comparison hL hp (vanishes_of_simultaneous h) hn

theorem smooth_selected {K : Type} (f : K → J) (j : K)
    (hL : ∀ i j, 1 ≤ L i j) (hp : 0 < p)
    (h : Lower a D ((J → ℝ) × P) p) (hn : n ≤ p) :
    Subsingleton (Homology (Discrete.selected (Sheet.Compact a D P L)
      (fun k => Sheet.Exterior a D P L (f k))) n) :=
  Sheet.selected_vanishes f j hL hp (vanishes_of_simultaneous h) hn

end HaefligerThurston.ThinArray
