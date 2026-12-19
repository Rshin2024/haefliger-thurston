import FourierTowerAdvance
/-!
# Exact one-step algebra and the two numerical diameter conclusions
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples HaefligerThurston.Refinement.Tuples Center Center.StageData Start

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {p : Bootstrap.Parameters} {X : Bootstrap.Tower p}
  {i k l K N d m : ℕ} {c : ℕ → ℝ} {U S : Set (Lifts ι)} {θ α : ℝ} {V : Set (Space ι)}

structure Gate (ι : Type) [Fintype ι] [DecidableEq ι] (p : Bootstrap.Parameters)
    (N d k : ℕ) (θ α : ℝ) : Prop where
  precision : p.N = ((N+2:ℕ):ℝ)
  offset : Cut.offset ι 1 ≤ p.s
  radius : p.ε ≤ θ
  small : θ * limit ι N d k ≤ 1
  finite : Need 0 (-θ) p.gross 1 (p.r₀-1)
  carry : α*p.κ+1 ≤ ((N+2:ℕ):ℝ)

namespace Gate
variable (v : Gate ι p N d k θ α)

omit [Nonempty ι] in
lemma window (v : Gate ι p N d k θ α) : Window ι p N d k θ := by
  have ht := p.εpos.le.trans v.radius
  have he : horizon ι N d k 1 ≤ limit ι N d k := Nat.le_add_right _ _
  exact ⟨v.precision,v.offset,v.radius,
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) ht).trans v.small,v.finite⟩

lemma numeric {a b c d : ℕ} (ht : 0≤θ) (he : θ * ((a+2*b*(c+d):ℕ):ℝ) ≤ 1) :
    θ*((b*c:ℕ):ℝ) ≤ 1/2 ∧ θ*((b*d:ℕ):ℝ) ≤ 1/2 := by
  push_cast at he ⊢
  have h₀ : 0 ≤ θ*a := by positivity
  have h₁ : 0 ≤ θ*((b:ℝ)*c) := by positivity
  have h₂ : 0 ≤ θ*((b:ℝ)*d) := by positivity
  constructor <;> linarith

omit [Nonempty ι] in
lemma margins (v : Gate ι p N d k θ α) :
    θ * ((Start.power ι N * Variation.power ι N (afterD ι N d (k+1)) : ℕ):ℝ) ≤ 1/2 ∧
    θ * ((Start.power ι N * Variation.power ι N (k+1+homCost ι N d) : ℕ):ℝ) ≤ 1/2 := by
  exact numeric (a:=horizon ι N d k 1) (p.εpos.le.trans v.radius) v.small

theorem local_step (v : Gate ι p N d k θ α) (ok : X.Ready i) (a : Raw X i K c U)
    (h : ∀ g ∈ S, RawPoint X i K θ U V g)
    (ht : Paid 0 (-θ) (X.T 0) (p.r₀-1)) (e : l<d)
    {z : (formalResolution ι (Tower.radius X i) N).index →₀ Normal (Actual ι)}
    (g : Terms (Start.Input (v.window.setup ok V) (torus ι) S
      ((formalResolution ι (Tower.radius X i) N).labels (prepare (v.window.setup ok V)) d) k l) m z) :
    let D := formalResolution ι (Tower.radius X i) N
    let π := torus ι
    let s := v.window.setup ok V
    let P := D.actual π s.t
    let C := D.actualCon π s.t
    let E := D.actualMark π s.t
    P.d (C.H z) + C.H (P.d z) = z - E.eps z • E.base ∧
    Terms (Result X i α (prepare s) π (π.ρ '' S) (D.labels (prepare s) d)
      (afterD ι N d (k+1)) (l-1))
      (m * Wall.Tuples.allowance (X.H i) (afterD ι N d (k+1))) (P.d z) ∧
    Terms (Result X i α (prepare s) π (π.ρ '' S) (D.labels (prepare s) d)
      (k+1+homCost ι N d) (l+1))
      (m * Wall.Tuples.allowance (X.H i) (k+1+homCost ι N d)) (C.H z) := by
  obtain ⟨u,b,w⟩ := v.window.contraction ok a h ht e g
  exact ⟨u,b.relax (fun _ => Tower.convert ok v.radius V v.carry v.margins.1),
    w.relax (fun _ => Tower.convert ok v.radius V v.carry v.margins.2)⟩

end Gate
end HaefligerThurston.Fourier.Tower
