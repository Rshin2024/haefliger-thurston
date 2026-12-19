import WallFullSpatial

/-! A single public statement naming the actual integral contraction
and its uniform cutoff-independent spatial cost. -/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples
open HaefligerThurston.Refinement.Tuples
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m N p r k M : ℕ}

open AffinePlot.Sheets
variable {G : Type} [Monoid G] {l q : ℕ}

open StageData Start
variable [Nonempty ι]

def horizon (ι : Type) [Fintype ι] [DecidableEq ι] (N p k q : ℕ) :=
  power ι N * max (fullPrice ι N p (k+1) q)
    (Upgrade.power ι N (k+1+homCost ι N p) q)

theorem one_step_contraction (s : Schedule ι H N) (S : Set (Lifts ι)) (e : l < p)
    {z : (formalResolution ι H N).index →₀ Normal (Actual ι)}
    (g : Terms (Input s (torus ι) S ((formalResolution ι H N).labels (prepare s) p) k l) m z)
    (a : ∀ f ∈ S, Initial s q f)
    (clock : s.t*s.R^horizon ι N p k q ≤ 1) :
    let U := formalResolution ι H N
    let π := torus ι
    let P := U.actual π s.t
    let C := U.actualCon π s.t
    let E := U.actualMark π s.t
    P.d (C.H z) + C.H (P.d z) = z - E.eps z • E.base ∧
    Terms ((prepare s).Spatial π (π.ρ '' S) (U.labels (prepare s) p) (afterD ι N p (k+1)) (l-1) q)
      (m * allowance ⌈H.val⌉₊ (afterD ι N p (k+1))) (P.d z) ∧
    Terms ((prepare s).Spatial π (π.ρ '' S) (U.labels (prepare s) p)
      (k+1+homCost ι N p) (l+1) q)
      (m * allowance ⌈H.val⌉₊ (k+1+homCost ι N p)) (C.H z) := by
  let U := formalResolution ι H N
  have a' := Upgrade.relax (s:=s) (Nat.mul_le_mul_left _ (le_max_left _ _)) clock
  have b' := Upgrade.relax (s:=s) (Nat.mul_le_mul_left _ (le_max_right _ _)) clock
  exact ⟨(U.actualCon (torus ι) s.t).contraction z,(one_step s S e g a a').1,
    U.entered_h (torus ι) s S (Nat.le_ceil _) e g a b'⟩

end HaefligerThurston.Fourier.Center
