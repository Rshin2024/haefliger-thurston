import FinishOrdinary
import PathsThinValue
import FourierRootPlaced

/-! Conjugation in the initial physical chart. No orthogonality
or determinant convention is required of the original embedding. -/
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

def reference := e.symm.trans (Placement.regroup D H).symm

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma composed (f : E ≃L[ℝ] F) (g : F ≃L[ℝ] G) (z : (ordinary E).A) :
    (linearMap g).linear ((linearMap f).linear z) = (linearMap (f.trans g)).linear z := by
  apply Placement.Linear.Model.on_gen (f:=(linearMap g).linear.comp (linearMap f).linear)
  intro n x
  simp only [AddMonoidHom.comp_apply,Placement.Linear.Model.Map.linear_gen]
  rfl

omit [DecidableEq ι] [Nonempty ι] in
lemma expansion_eq (i : ℕ) :
    (Root.expand e γ i).trans (homothety (Space ι) (-T.height i)) =
    (T.chart D H i).trans (reference e).symm := by
  apply ContinuousLinearEquiv.ext
  funext z
  change Real.exp (-T.height i) • e (stretch (ℝ × D) H (γ.val i) z) =
    e (Placement.regroup D H (T.chart D H i z))
  rw [T.chart_at,map_smul,map_smul]
  unfold Stage.expansion
  rw [ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.apply_symm_apply]

omit [DecidableEq ι] [Nonempty ι] in
lemma expansion_formula (i : ℕ) (z : (ordinary ((ℝ × D) × H)).A) :
    Root.readAt (homothety (Space ι) (-T.height i))
        ((linearMap (Root.expand e γ i)).linear z) =
      _root_.HaefligerThurston.Vertical.project (FiniteSlot.model (Space ι))
        ((Receipt.embed (Space ι)).linear ((linearMap (reference e).symm).linear
          ((linearMap (T.chart D H i)).linear z))) := by
  rw [Root.readAt,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,composed,
    expansion_eq,composed]

end HaefligerThurston.Finish
