import WallActualResolution

/-! The controlled one-step resolution on actual torus maps.
There is no remaining assumption about the formal resolution. -/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples
open HaefligerThurston.Refinement.Tuples
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m N p r k M : ℕ}

open AffinePlot.Sheets
variable {G : Type} [Monoid G] {l q : ℕ}
namespace StageData
variable (U : StageData ι H N) (π : Projection ι G)


open Start

theorem entered [Nonempty ι] (s : Schedule ι H N) (S : Set (Lifts ι))
    (h : H.val ≤ M) (e : l < p) {z : U.index →₀ Normal G}
    (g : Terms (Input s π S (U.labels (prepare s) p) k l) m z)
    (a : ∀ f ∈ S, Initial s q f)
    (clock : s.t*s.R^(power ι N * fullPrice ι N p (k+1) q) ≤ 1) :
    Terms ((prepare s).Spatial π (π.ρ '' S) (U.labels (prepare s) p) (afterD ι N p (k+1)) (l-1) q)
      (m * allowance M (afterD ι N p (k+1))) ((U.actual π s.t).d z) ∧
    Terms ((prepare s).Spatial π (π.ρ '' S) (U.labels (prepare s) p) (afterH ι N p (k+1)) (l+1) q)
      (m * allowance M (afterH ι N p (k+1))) ((U.actualFill π s.t).value l z) :=
  transfer_from_lifts s π S (U.row_bound (prepare s) p h) (U.fill_bound (prepare s) p h)
    e g a clock

end StageData

open StageData Start
variable [Nonempty ι]

theorem one_step (s : Schedule ι H N) (S : Set (Lifts ι)) (e : l < p)
    {z : (formalResolution ι H N).index →₀ Normal (Actual ι)}
    (g : Terms (Input s (torus ι) S ((formalResolution ι H N).labels (prepare s) p) k l) m z)
    (a : ∀ f ∈ S, Initial s q f)
    (clock : s.t*s.R^(power ι N * fullPrice ι N p (k+1) q) ≤ 1) :
    let U := formalResolution ι H N
    let π := torus ι
    Terms ((prepare s).Spatial π (π.ρ '' S) (U.labels (prepare s) p) (afterD ι N p (k+1)) (l-1) q)
      (m * allowance ⌈H.val⌉₊ (afterD ι N p (k+1))) ((U.actual π s.t).d z) ∧
    Terms ((prepare s).Spatial π (π.ρ '' S) (U.labels (prepare s) p) (afterH ι N p (k+1)) (l+1) q)
      (m * allowance ⌈H.val⌉₊ (afterH ι N p (k+1))) ((U.actualFill π s.t).value l z) :=
  (formalResolution ι H N).entered (torus ι) s S (Nat.le_ceil H.val) e g a clock

end HaefligerThurston.Fourier.Center
