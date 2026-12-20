import FiniteCritical.Control
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Shared definitions for the two-color family in dimension 2d -/
noncomputable section
namespace HTFamily
open Equiv Metric MeasureTheory Filter
open scoped ContDiff Topology

abbrev I (d : ℕ) := Fin (2*d)
abbrev E (d : ℕ) := EuclideanSpace ℝ (I d)
abbrev D (d : ℕ) := Perm (E d)
abbrev Ind (d : ℕ) := Fin d → I d
abbrev Tensor (d : ℕ) := Ind d → ℝ
abbrev Matrix (d : ℕ) := E d →L[ℝ] E d
abbrev Scalar (d : ℕ) := E d → ℝ
abbrev Weight (d : ℕ) := ℕ → Scalar d
abbrev Maps (d : ℕ) := ℕ → D d
abbrev Probe (d : ℕ) := ℕ → E d → Tensor d

variable {d : ℕ}

def basis (i : I d) : E d := EuclideanSpace.single i 1
def dot (x y : Tensor d) : ℝ := ∑ i, x i * y i
def power (v : E d) : Tensor d := fun a => ∏ j, v (a j)
def trans (A : Matrix d) (u : E d) : E d :=
  WithLp.toLp 2 fun i => inner ℝ u (A (basis i))
def dual (q : E d) : E d := (‖q‖ ^ 2)⁻¹ • q

def ctrl (C : ℝ) (f : D d) : Prop :=
  Critical.Small (d+1) C C f ∧ Critical.Small (d+1) C C f⁻¹

def uniformD (g : Maps d) : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ n, ctrl C (g n)

def lip (w : Weight d) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ (∀ n x, |w n x| ≤ C) ∧
    ∀ n x y, |w n x - w n y| ≤ C * dist x y

def jac (f : D d) (x : E d) : ℝ := (fderiv ℝ (f : E d → E d) x).det

def form (f : D d) (x : E d) : Tensor d :=
  fun a => iteratedFDeriv ℝ d (fun y => Real.log |jac f y|) x (fun j => basis (a j))

def half (g : Maps d) (u : Weight d) : Weight d :=
  fun n x => Real.sqrt (jac (g n) x) * u n (g n x)

def shift (h : Maps d) (w : Weight d) : Weight d :=
  fun m y => w m ((h m)⁻¹ y)

def signal (u : Weight d) : Prop :=
  (∀ n, Continuous (u n)) ∧
  ∃ C : ℝ, 1 ≤ C ∧ (∀ n x, |u n x| ≤ C) ∧ ∀ n x, C < ‖x‖ → u n x = 0

def good (U : Probe d) : Prop :=
  (∀ n, Continuous (U n)) ∧ ∃ C : ℝ, 1 ≤ C ∧
  (∀ n x, ‖U n x‖ ≤ C) ∧ ∀ n x, C < ‖x‖ → U n x = 0

def test (X Y : Probe d) (w : Weight d) (n : ℕ) : ℝ :=
  ∫ x, w n x * dot (X n x) (Y n x)

def observe (f : Maps d) (T : Probe d) (w : Weight d) (n : ℕ) : ℝ :=
  test (fun k => form (f k)) T w n

def corr (u v : Weight d) (w : Weight d) (n : ℕ) : ℝ :=
  ∫ x, w n x * u n x * v n x

def err {d : ℕ} (U : Probe d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, ‖U n x‖ ≤ ε

structure Waves (Z : Weight d) (T : Fin 2 → Maps d → Probe d) : Prop where
  scalar : signal Z
  positive : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ∫ x, Z n x ^ 2
  regular : ∀ i a, uniformD a → good (T i a)
  gram : ∀ i j a b w, uniformD a → uniformD b → lip w →
    Tendsto (fun n => test (T i a) (T j b) w n -
      (if i = j then corr (half a Z) (half b Z) w n else 0)) atTop (𝓝 0)
  weak : ∀ i a w l, uniformD a → lip w →
    Tendsto (fun n => ∫ x, w n x * T i a n x l) atTop (𝓝 0)
  rule : ∀ i a w g h, uniformD a → lip w → uniformD g → uniformD h →
    Tendsto (fun n => observe (g*h) (T i a) w n - observe h (T i a) w n -
      observe g (T i (a*h⁻¹)) (shift h w) n) atTop (𝓝 0)

structure Experiment (f g : Maps d) (Z : Weight d) (T : Fin 2 → Maps d → Probe d) : Prop
    extends Waves Z T where
  left : err ((fun n => form (f n)) - T 0 1)
  right : err ((fun n => form (g n)) - T 1 1)

def Generator (d : ℕ) : Prop :=
  ∀ (x : E d) (r δ : ℝ), 0 < r → 0 < δ →
    ∃ f g : Maps d, uniformD f ∧ uniformD g ∧
      (∀ n, Critical.Small (d+1) (‖x‖+r) δ (f n) ∧
            Critical.Small (d+1) (‖x‖+r) δ (g n) ∧
            Critical.Shift.Supported (closedBall x r) (f n) ∧
            Critical.Shift.Supported (closedBall x r) (g n) ∧
            ∀ y, f n y = y ∨ g n y = y) ∧
      ∃ Z T, Experiment f g Z T

end HTFamily
