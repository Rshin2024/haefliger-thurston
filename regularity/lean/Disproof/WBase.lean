import Disproof.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace HTNegative
open Equiv Metric MeasureTheory Filter
open scoped Topology ContDiff

def wh (n : ℕ) : ℝ := (2 : ℝ)^n
abbrev Cell (n : ℕ) := Fin ((2^n)^8) × Fin ((2^n)^8)
def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

structure Tone where
  color : Fin 2
  freq : E
  phase : ℝ

structure Valid (n : ℕ) (τ : ℝ) (u : Tone) : Prop where
  low : wh n ^ 10 ≤ u.freq u.color
  high : ‖u.freq‖ ≤ 4 * wh n ^ 11
  main : ‖u.freq‖ ≤ 4 * u.freq u.color
  off : ∀ i, i ≠ u.color → |u.freq i| ≤ τ * u.freq u.color

def Tone.eval (u : Tone) (i : Fin 2) (y : E) : ℝ :=
  if i = u.color then Real.cos (inner ℝ u.freq y + u.phase) else 0

structure ToneLaw {Ω : Type} [Fintype Ω] (n : ℕ) (τ ε : ℝ) (u : Ω → Tone) : Prop where
  valid : ∀ a, Valid n τ (u a)
  zero : ∀ (i : Fin 2) x, avg (fun a => (u a).eval i x) = 0
  disjoint : ∀ x y, avg (fun a => (u a).eval 0 x * (u a).eval 1 y) = 0
  energy : ∀ x, avg (fun a => ((u a).eval 0 x)^2) = 1/4
  same : ∀ x y, dist x y ≤ 1 →
    |avg (fun a => (u a).eval 0 x * (u a).eval 0 y) -
     avg (fun a => (u a).eval 1 x * (u a).eval 1 y)| ≤ ε

structure Probe (C : ℝ) where
  g : D
  h : D
  w : Field
  cg : ctrl C g
  ch : ctrl C h
  cw : ∀ x, |w x| ≤ C
  lw : ∀ x y, |w x - w y| ≤ C * dist x y

structure Grid (n : ℕ) where
  center : Cell n → E
  bump : Cell n → Field
  amp : ℝ

def Grid.wave {n : ℕ} (G : Grid n) (z : Cell n → Tone) (i : Fin 2) (y : E) : ℝ :=
  ∑ j, G.amp * G.bump j y * (z j).eval i y

end HTNegative

