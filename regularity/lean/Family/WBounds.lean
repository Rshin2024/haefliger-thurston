import Family.WPInterface

noncomputable section
namespace HTFamily
open Metric Filter MeasureTheory
open scoped Topology ContDiff

variable {d n : ℕ}

def mixCost (A B : Matrix d) (θ : E d) : ℝ :=
  dot (ampT A θ) (ampT B θ) - Real.sqrt A.det * Real.sqrt B.det

structure MatCost (d : ℕ) (C K : ℝ) : Prop where
  det : ∀ A : Matrix d, MatOK C A → A.det ≤ K
  root : ∀ A : Matrix d, MatOK C A → Real.sqrt A.det ≤ K
  rst : ∀ A B : Matrix d, MatOK C A → MatOK C B →
    |Real.sqrt A.det - Real.sqrt B.det| ≤ K * Real.sqrt ‖A-B‖
  amp : ∀ (A : Matrix d) (θ : E d), MatOK C A → ‖θ‖ = 1 → ‖ampT A θ‖ ≤ K
  acl : ∀ (A B : Matrix d) (θ : E d), MatOK C A → MatOK C B → ‖θ‖ = 1 →
    ‖ampT A θ - ampT B θ‖ ≤ K * ‖A-B‖
  mix : ∀ (A B : Matrix d) (θ : E d), MatOK C A → MatOK C B → ‖θ‖ = 1 →
    |mixCost A B θ - sameCost A θ| ≤ K * ‖A-B‖

def MatCosts (d : ℕ) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 1 ≤ K ∧ MatCost d C K

structure UnitData {x : E d} {r β a L C : ℝ} {G : Grid d n}
    (p : ProbeCfg d C) (z : Cell d n → Tone d)
    (hG : GridData x r β a L G) (b : ℝ) : Prop where
  wc : ∀ i, Continuous (G.wave z i)
  tc : ∀ i, Continuous (G.tensor z i p.g)
  ws : ∀ i y, |G.wave z i y| ≤ a
  ts : ∀ i y, ‖G.tensor z i p.g y‖ ≤ b
  wo : ∀ i y, ‖x‖ + r < ‖y‖ → G.wave z i y = 0
  toff : ∀ i y, waveRadius x r C < ‖y‖ → G.tensor z i p.g y = 0
  pc : ∀ k, Continuous (pt p k G z)
  ps : ∀ k y, |pt p k G z y| ≤ b
  po : ∀ k y, waveRadius x r C < ‖y‖ → pt p k G z y = 0
  int : ∀ k, Integrable (pt p k G z)
  cint : ∀ k, Integrable (centerPt G k)
  coff : ∀ k y, waveRadius x r C < ‖y‖ → centerPt G k y = 0

def Envelope (d : ℕ) : Prop :=
  ∀ C a : ℝ, 1 ≤ C → 0 < a →
    ∃ b : ℝ, 1 ≤ b ∧
      ∀ {x : E d} {r β L : ℝ} {n : ℕ} {G : Grid d n},
        0 < r → ∀ hG : GridData x r β a L G,
        ∀ (p : ProbeCfg d C) (z : Cell d n → Tone d), (∀ i, Valid n (z i)) → UnitData p z hG b

def pay (p : ProbeCfg d C) (t : ℝ) (y : E d) : ℝ :=
  if dist (p.g y) (p.h y) ≤ t then
    ‖fderiv ℝ (p.g : E d → E d) y - fderiv ℝ (p.h : E d → E d) y‖ else 0

def WavePoint (d : ℕ) : Prop :=
  ∀ C a : ℝ, 1 ≤ C → 0 < a →
    ∃ b : ℝ, 1 ≤ b ∧ ∀ {x : E d} {r β L η t : ℝ} {n : ℕ} {G : Grid d n}
      {Ω : Type} [Fintype Ω] [Nonempty Ω] {u : Ω → Tone d},
      GridData x r β a L G → ToneLaw n C η u →
      0 < η → 2 * (L * (wh n ^ 8)⁻¹) ≤ t → t ≤ 1 →
      ∀ (p : ProbeCfg d C) (k : ObsKind d) (y : E d),
        |avg (fun z => pt p k G (sample u z) y) - centerPt G k y| ≤ b * (η + pay p t y)

end HTFamily

