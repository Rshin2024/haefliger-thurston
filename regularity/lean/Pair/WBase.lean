import Pair.Frequency
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.DeriveFintype

noncomputable section
namespace HTPair
open Equiv Metric MeasureTheory Filter
open scoped Topology ContDiff

def wh (n : ℕ) : ℝ := (2:ℝ)^n
def band (n k : ℕ) : ℝ := wh n ^ 10 * wh k
abbrev Cell (d : Shape) (n : ℕ) := I d → Fin ((2^n)^8)

def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

structure Tone (d : Shape) where
  color : Fin d.p
  θ : E d
  ρ : ℝ
  phase : ℝ
  band : ℕ
  q : Freq d

variable {d : Shape} {n : ℕ}

structure Valid (n : ℕ) (u : Tone d) : Prop where
  unit : ‖u.θ‖ = 1
  low : wh n ^ 10 ≤ u.ρ
  high : u.ρ ≤ 4 * wh n ^ 11
  idx : u.band < n
  floor : band n u.band ≤ u.ρ
  ceil : u.ρ ≤ 2 * band n u.band
  dir : u.θ = HTPair.unit d u.q
  rad : u.ρ = band n u.band * ‖u.q.val‖

def Tone.eval (u : Tone d) (i : Fin d.p) (y : E d) : ℝ :=
  if i = u.color then Real.cos (u.ρ * inner ℝ u.θ y + u.phase) else 0

structure Grid (d : Shape) (n : ℕ) where
  center : Cell d n → E d
  bump : Cell d n → Scalar d
  amp : ℝ

def Grid.wave (G : Grid d n) (z : Cell d n → Tone d) (i : Fin d.p) (y : E d) : ℝ :=
  ∑ j, G.amp * G.bump j y * (z j).eval i y

def Grid.tensor (G : Grid d n) (z : Cell d n → Tone d) (i : Fin d.p)
    (a : D d) (y : E d) (l : Ind d) : ℝ :=
  jac a y * ∑ j, G.amp * G.bump j (a y) * (z j).eval i (a y) *
    power (dual (trans (fderiv ℝ (a : E d → E d) y) (z j).θ)) l

def Grid.total (G : Grid d n) (y : E d) := ∑ j, G.bump j y

def ampT (A : Matrix d) (θ : E d) : Tensor d :=
  fun l => A.det * power (dual (trans A θ)) l

def Grid.probe (G : Grid d n) (z : Cell d n → Tone d) (i : Fin d.p)
    (a : D d) (W : Weight d) (y : E d) (l : Ind d) : ℝ :=
  jac a y * ∑ j, G.amp * G.bump j (a y) * W (z j).band (a y) * (z j).eval i (a y) *
    power (dual (trans (fderiv ℝ (a : E d → E d) y) (z j).θ)) l

structure Slow (N : ℕ → ℕ) (W : ℕ → Weight d) : Prop where
  bound : ∀ m k x, |W m k x| ≤ 1
  lip : ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ m k, k < N m → ∀ x y,
    |W m k x - W m k y| ≤ η m * band (N m) k * dist x y

def Grid.mass (G : Grid d n) (W : Weight d) : ℝ :=
  avg (fun k : Fin n => ∫ x, G.amp^2 * (G.total x)^2 * W k.val x / (2*(d.p:ℝ)))

end HTPair
