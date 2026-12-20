import FiniteCritical.Control
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Shared definitions for the two-color family in dimension n -/
noncomputable section
namespace HTPair
open Equiv Metric MeasureTheory Filter
open scoped ContDiff Topology

structure Shape where
  n : ℕ
  d : ℕ
  hd : 0 < d
  low : n < 2*d
  hdims : 1 ≤ n

abbrev Shape.p (_d : Shape) := 2

lemma Shape.hp (s : Shape) : 2 ≤ s.p := le_rfl
lemma Shape.hn (s : Shape) : 0 < s.n := s.hdims
lemma Shape.hi (s : Shape) : s.n ≤ s.p*s.d := s.low.le

instance (s : Shape) : NeZero s.n := ⟨s.hn.ne'⟩
instance (s : Shape) : NeZero s.d := ⟨s.hd.ne'⟩


abbrev I (d : Shape) := Fin d.n
abbrev E (d : Shape) := EuclideanSpace ℝ (I d)
abbrev D (d : Shape) := Perm (E d)
abbrev Ind (d : Shape) := Fin d.d → I d
abbrev Tensor (d : Shape) := Ind d → ℝ
abbrev Matrix (d : Shape) := E d →L[ℝ] E d
abbrev Scalar (d : Shape) := E d → ℝ
abbrev Weight (d : Shape) := ℕ → Scalar d
abbrev Maps (d : Shape) := ℕ → D d
abbrev Probe (d : Shape) := ℕ → E d → Tensor d

variable {d : Shape}

def basis (i : I d) : E d := EuclideanSpace.single i 1
def dot (x y : Tensor d) : ℝ := ∑ i, x i * y i
def power (v : E d) : Tensor d := fun a => ∏ j, v (a j)
def trans (A : Matrix d) (u : E d) : E d :=
  WithLp.toLp 2 fun i => inner ℝ u (A (basis i))
def dual (q : E d) : E d := (‖q‖ ^ 2)⁻¹ • q

def ctrl (C : ℝ) (f : D d) : Prop :=
  Critical.Small (d.d+1) C C f ∧ Critical.Small (d.d+1) C C f⁻¹

def uniformD (g : Maps d) : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ n, ctrl C (g n)

def lip (w : Weight d) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ (∀ n x, |w n x| ≤ C) ∧
    ∀ n x y, |w n x - w n y| ≤ C * dist x y

def jac (f : D d) (x : E d) : ℝ := (fderiv ℝ (f : E d → E d) x).det

def form (f : D d) (x : E d) : Tensor d :=
  fun a => iteratedFDeriv ℝ d.d (fun y => Real.log |jac f y|) x (fun j => basis (a j))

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

def err {d : Shape} (U : Probe d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, ‖U n x‖ ≤ ε


end HTPair
