import FinishOne

/-! The zero placement recovers precisely the original compact
homology class in the chosen linear coordinates. -/
noncomputable section
namespace HaefligerThurston.Finish
open Fourier Fourier.Tower Paths
open Smooth ThinArray
open Placement.Linear (slots family ordinary linearMap axis evaluate Below Relabel)
open Placement.Linear.Initial (homothety)
open Placement.Linear.Initial.One (weight rows slot_formula compression)
open scoped Classical Diagram
variable {ι D H : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q Unit}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a Unit)

variable (e : Space ι ≃L[ℝ] ℝ × D × H) (l : ℝ)
  (z : (ordinary (Space ι)).complex.cycles (n+1))

variable (low : Below (D × H) (n+1))

omit [DecidableEq ι] [Nonempty ι] in
lemma canonical :
    rows.ordinaryValue () low ((slots weight ℝ (D × H)).Q.cls (n+1) (oneCycle e l z)) =
      (ordinary (ℝ × D × H)).complex.cls (n+1) (compressed e l z) := by
  let u := (Placement.Linear.axis weight ℝ (D × H) ()).chain.cyc (n+1) (compressed e l z)
  refine (Placement.Linear.Initial.One.canonical low
    ((family weight ℝ (D × H)).complex.cls _ u)).trans ?_
  exact congrArg ((ordinary (ℝ × D × H)).complex.cls (n+1))
    (Subtype.ext (slot_formula (compressed e l z).val))

lemma parallel :
    (B.basic.rootSend.comp (reweight B.basic.rootWeight)).Parallel rows.defaultPlan
      B.basic.stations.defaultPlan := ⟨fun _ => rfl,rfl,rfl⟩

lemma single_value :
    B.basic.stations.ordinaryValue () low ((B.basic.rootSend.projected ℝ (D × H)).map (n+1)
      ((slots B.basic.rootWeight ℝ (D × H)).Q.cls (n+1) (single B e l z))) =
      (ordinary (ℝ × D × H)).complex.cls (n+1) (compressed e l z) := by
  let x := (slots weight ℝ (D × H)).Q.cls (n+1) (oneCycle e l z)
  have h := Relabel.project_comp (D:=ℝ) (P:=D × H) B.basic.rootSend
    (reweight B.basic.rootWeight) x
  exact (congrArg (B.basic.stations.ordinaryValue () low) h).trans
    ((rows.ordinary_natural (parallel B) () low x).trans (canonical e l z low))

end HaefligerThurston.Finish
