import FiniteCritical.Control
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
namespace HTNegative
open Equiv Metric MeasureTheory Filter
open scoped Topology ContDiff
abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev D := Equiv.Perm E
abbrev Field := E → ℝ
abbrev Seq := ℕ → Field
abbrev Maps := ℕ → D

def basis (i : Fin 2) : E := EuclideanSpace.single i 1

def ctrl (C : ℝ) (f : D) : Prop :=
  Critical.Small 2 C C f ∧ Critical.Small 2 C C f⁻¹

def uniformD (g : Maps) : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ n, ctrl C (g n)

def lip (w : Seq) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ (∀ n x, |w n x| ≤ C) ∧
    ∀ n x y, |w n x - w n y| ≤ C * dist x y

def signal (u : Seq) : Prop :=
  (∀ n, Continuous (u n)) ∧
  ∃ C : ℝ, 1 ≤ C ∧ (∀ n x, |u n x| ≤ C) ∧ ∀ n x, C < ‖x‖ → u n x = 0

def energy (u : Field) : ℝ := ∫ x, u x ^ 2

def corr (u v : Seq) (g h : Maps) (w : Seq) (n : ℕ) : ℝ :=
  ∫ x, w n x * u n (g n x) * v n (h n x)

def logJac (f : D) (x : E) : ℝ :=
  Real.log |(fderiv ℝ (f : E → E) x).det|

def c (f : D) (i : Fin 2) (x : E) : ℝ :=
  fderiv ℝ (logJac f) x (basis i)

structure Waves (u v : Seq) : Prop where
  left : signal u
  right : signal v
  same : ∀ g h : Maps, uniformD g → uniformD h → ∀ w : Seq, lip w →
    Tendsto (fun n => corr u u g h w n - corr v v g h w n) atTop (𝓝 0)
  cross : ∀ g h : Maps, uniformD g → uniformD h → ∀ w : Seq, lip w →
    Tendsto (corr u v g h w) atTop (𝓝 0)
  weakL : ∀ w : Seq, lip w → Tendsto (fun n => ∫ x, w n x * u n x) atTop (𝓝 0)
  weakR : ∀ w : Seq, lip w → Tendsto (fun n => ∫ x, w n x * v n x) atTop (𝓝 0)

structure Near (f g : Maps) (u v : Seq) : Prop where
  nonzero : ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, a ≤ energy (u n)
  close : ∀ᶠ n in atTop,
    energy (c (f n) 0 - u n) + energy (c (f n) 1) +
    energy (c (g n) 0) + energy (c (g n) 1 - v n) ≤ energy (u n) / 100

def Generator : Prop :=
  ∀ (x : E) (r δ : ℝ), 0 < r → 0 < δ →
    ∃ (f g : Maps) (u v : Seq), uniformD f ∧ uniformD g ∧
      (∀ n, Critical.Small 2 (‖x‖+r) δ (f n) ∧
            Critical.Small 2 (‖x‖+r) δ (g n) ∧
            Critical.Shift.Supported (closedBall x r) (f n) ∧
            Critical.Shift.Supported (closedBall x r) (g n) ∧
            ∀ y : E, f n y = y ∨ g n y = y) ∧
      Waves u v ∧ Near f g u v

end HTNegative
