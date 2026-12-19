import HigherRealTorusRun
import FourierMixEdge
/-!
# Single-pass readout interface for the preliminary torus correction

σ is the working scale. The true template time may be taken to be σ².
The input exponent is independent of the requested precision. The
input derivative threshold and high price are allowed to be chosen
after the finite output order and precision.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Pass
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Prelim

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} {b : Phase.Frame ι}

def cloud (ι : Type) [Fintype ι] (k : ℕ) (ε : ℝ) (r₀ : ℕ) (M : ℕ→ℝ) :
    Set (Actual ι) :=
  {a | (torus ι).ρ (Mix.pick a) = a ∧ torusGauge (Mix.pick a) k ≤ ε ∧
    ∀ r, r₀≤r → torusGauge (Mix.pick a) r ≤ M r}

def pairs (A : Set (Actual ι)) (ε : ℝ) : Set (Actual ι × Actual ι) :=
  {ab | ab.1∈A ∧ ab.2∈A ∧ Near ε (action (Mix.pick ab.1)) (action (Mix.pick ab.2))}

def precise (A : Set (Actual ι)) (k : ℕ) (ε : ℝ) : Set (Actual ι × Actual ι) :=
  {ab | ab.1∈A ∧ ab.2∈A ∧
    Rapid.Size (action (Mix.pick ab.1)-action (Mix.pick ab.2)) k ε}

def input (S : TorusJets.Schedule b q) := 2*(S.d 0+1)

def high (K : ℕ→ℝ) (C : ℕ) (σ : ℝ) (M : ℕ→ℝ) :=
  fun r => K r * (σ^C)⁻¹ * M r

def Offer (S : TorusJets.Schedule b q) (n h P : ℕ) : Prop :=
  ∃ (N : ℕ) (hN : S.d 0 < N) (L : (S.tower hN).Filled q)
    (k Q C rmin : ℕ) (K : ℕ→ℝ) (δ : ℝ),
    (∀ r, 1≤K r) ∧ 0 < δ ∧
    ∀ (σ : ℝ), 0 < σ → σ ≤ 1 → σ ≤ δ →
    ∀ (r₀ : ℕ), rmin ≤ r₀ → ∀ (M : ℕ→ℝ), (∀ r, 1≤M r) →
    ∃ read : ∀ j, Prelim.Read (S.tower hN) (Actual ι) j,
    let A := cloud ι k (σ^input S) r₀ M
    let B := cloud ι h σ r₀ (high K C σ M)
    Prelim.Tests L (read (n+1)) (read n) A B (precise A k (σ^Q)) (pairs B (σ^P))

def Readout (S : TorusJets.Schedule b q) := ∀ n < q, ∀ h P, Offer S n h P

end HaefligerThurston.Fourier.Tower.Pass
