import ValueRoot
import FourierRootOrdinary
import PathsThinInduction

/-! The root of an ordinary batch is one actual station. -/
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

def reweight (w : Weight Unit) : Relabel weight w where
  slot := Function.Embedding.refl _
  bound := ⟨w.val (),w.positive (),by
    intro i;change w.val i ≤ w.val ()*1
    rw [mul_one]⟩

variable (e : Space ι ≃L[ℝ] ℝ × D × H) (l : ℝ)
  (z : (ordinary (Space ι)).complex.cycles (n+1))

def compressed :=
  (linearMap e).chain.cyc (n+1)
    ((linearMap (homothety (Space ι) l)).chain.cyc (n+1) z)

def oneCycle :=
  (slots weight ℝ (D × H)).project.cyc (n+1)
    ((Placement.Linear.axis weight ℝ (D × H) ()).chain.cyc (n+1) (compressed e l z))

omit [DecidableEq ι] [Nonempty ι] in
lemma one_read :
    (oneCycle e l z).val () = (linearMap e).linear
      ((linearMap (homothety (Space ι) l)).linear z.val) :=
  slot_formula (compressed e l z).val

def single :=
  ((reweight B.basic.rootWeight).projected ℝ (D × H)).cyc (n+1) (oneCycle e l z)

lemma single_represents (h : B.compressedSeed (B.root ()) =
    Root.readAt (homothety (Space ι) l) z.val) :
    B.basic.Represents e (single B e l z) := by
  intro i
  cases i
  have r : (single B e l z).val () = (oneCycle e l z).val () :=
    (reweight B.basic.rootWeight).zero_hit _ ()
  rw [Root.identified,r,one_read,Placement.Linear.linear_restore]
  exact h

end HaefligerThurston.Finish
