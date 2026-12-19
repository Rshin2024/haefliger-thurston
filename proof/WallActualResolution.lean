import WallFormalResolution
import FourierTransfer

/-! Integral filling over the actual group, unconditionally in each
degree. The same data are used for all spatial and label tests. -/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples
open HaefligerThurston.Refinement.Tuples
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m N p r k M : ℕ}

open AffinePlot.Sheets
variable {G : Type} [Monoid G] {l q : ℕ}
namespace StageData
variable (U : StageData ι H N) (π : Projection ι G)


def actual (t : ℝ) : Matrix (shape G) U.height :=
  transfer (π.evaluate t) (U.X t)

def actualMark (t : ℝ) : Mark (U.actual π t) :=
  transferMark (π.evaluate t) (U.base t)

def actualFill (t : ℝ) : (U.actual π t).Filler :=
  transfer_fill (π.evaluate t) (U.X t) (π.sectionAt H N t) (U.fill t)

lemma actual_fills (t : ℝ) (l : ℕ) (z : U.index →₀ Normal G)
    (g : z ∈ graded (shape G) U.height l) (c : (U.actual π t).d z = 0)
    (e : (U.actualMark π t).eps z = 0) :
    (U.actual π t).d ((U.actualFill π t).value l z) = z :=
  (U.actualFill π t).fills l z g c ((U.actualMark π t).reduced.mpr e)

def afterD (ι : Type) [Fintype ι] [DecidableEq ι] (N p k : ℕ) :=
  k+rowCost (uniformCost ι N p) p+3

def afterH (ι : Type) [Fintype ι] [DecidableEq ι] (N p k : ℕ) :=
  k+fillCost (uniformCost ι N p) (uniformCost ι N p) p

def fullPrice (ι : Type) [Fintype ι] [DecidableEq ι] (N p k q : ℕ) :=
  precisionCost ι N q k (uniformCost ι N p) (uniformCost ι N p) p

variable [Nonempty ι] (s : Schedule ι H N) (raw : Set G)

theorem estimated (h : H.val ≤ M) (e : l < p)
    {z : U.index →₀ Normal G} (g : Terms (s.RawItem π raw (U.labels s p) k l) m z)
    (a : Upgrade.Raw s π raw q) (clock : s.t*s.R^fullPrice ι N p k q ≤ 1) :
    Terms (s.Spatial π raw (U.labels s p) (afterD ι N p k) (l-1) q)
      (m * allowance M (afterD ι N p k)) ((U.actual π s.t).d z) ∧
    Terms (s.Spatial π raw (U.labels s p) (afterH ι N p k) (l+1) q)
      (m * allowance M (afterH ι N p k)) ((U.actualFill π s.t).value l z) :=
  s.spatial_transfer π raw (U.row_bound s p h) (U.fill_bound s p h) e g a clock

end StageData
end HaefligerThurston.Fourier.Center
