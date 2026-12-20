import Family.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.DeriveFintype

noncomputable section
namespace HTFamily
open Equiv Metric MeasureTheory Filter
open scoped Topology ContDiff

def wh (n : ℕ) : ℝ := (2:ℝ)^n
abbrev Cell (d n : ℕ) := I d → Fin ((2^n)^8)

def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

structure Tone (d : ℕ) where
  color : Fin 2
  θ : E d
  ρ : ℝ
  phase : ℝ

variable {d n : ℕ}

structure Valid (n : ℕ) (u : Tone d) : Prop where
  unit : ‖u.θ‖ = 1
  low : wh n ^ 10 ≤ u.ρ
  high : u.ρ ≤ 4 * wh n ^ 11

def Tone.eval (u : Tone d) (i : Fin 2) (y : E d) : ℝ :=
  if i = u.color then Real.cos (u.ρ * inner ℝ u.θ y + u.phase) else 0

structure Grid (d n : ℕ) where
  center : Cell d n → E d
  bump : Cell d n → Scalar d
  amp : ℝ

def Grid.wave (G : Grid d n) (z : Cell d n → Tone d) (i : Fin 2) (y : E d) : ℝ :=
  ∑ j, G.amp * G.bump j y * (z j).eval i y

def Grid.tensor (G : Grid d n) (z : Cell d n → Tone d) (i : Fin 2)
    (a : D d) (y : E d) (l : Ind d) : ℝ :=
  jac a y * ∑ j, G.amp * G.bump j (a y) * (z j).eval i (a y) *
    power (dual (trans (fderiv ℝ (a : E d → E d) y) (z j).θ)) l

structure ProbeCfg (d : ℕ) (C : ℝ) where
  g : D d
  h : D d
  w : Scalar d
  cg : ctrl C g
  ch : ctrl C h
  cw : ∀ x, |w x| ≤ C
  lw : ∀ x y, |w x-w y| ≤ C * dist x y

inductive ObsKind (d : ℕ)
  | gram (i j : Fin 2)
  | weak (i : Fin 2) (l : Ind d)
  | mass
  deriving Fintype, DecidableEq

end HTFamily

