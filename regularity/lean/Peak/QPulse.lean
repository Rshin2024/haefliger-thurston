import Peak.WObs
import Peak.WGridInterface

/-! Single-cell estimate for the comparison of nearby probes. -/
noncomputable section
namespace Peak.Q
open Metric MeasureTheory Filter
open scoped Topology
variable {d : Shape} {n : ℕ}


def sqdiff (p q : Tensor d) := dot p p - 2 * dot p q + dot q q

def OneBound (d : Shape) (C a L M : ℝ) : Prop :=
  ∀ {n : ℕ} {x : E d} {r β : ℝ} {G : Grid d n}, GridData x r β a L G →
  ∀ {g h : D d}, ctrl C g → ctrl C h →
  ∀ {t : Tone d}, Valid n t →
  ∀ {W : Weight d}, (∀ y, |W t.band y| ≤ 1) →
    (∀ y z, |W t.band y - W t.band z| ≤ band n t.band * dist y z) →
  ∀ (q : Cell d n) (i : Fin d.p) (y : E d),
    |sqdiff (G.pulse q t i g W y) (G.pulse q t i h W y)| ≤ M *
      (min 1 (band n t.band * dist (g y) (h y)) +
      ‖fderiv ℝ (g : E d → E d) y - fderiv ℝ (h : E d → E d) y‖)

def OneEstimates (d : Shape) : Prop :=
  ∀ C a L : ℝ, 1 ≤ C → 0 < a → 1 ≤ L → ∃ M : ℝ, 0 < M ∧ OneBound d C a L M

end Peak.Q
