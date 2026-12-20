import Family.WGridInterface
import Family.WSInterface
import Family.PNetInterface

noncomputable section
namespace HTFamily
open Equiv Metric MeasureTheory Filter
open scoped Topology ContDiff

variable {d n : ℕ} {C : ℝ}

def pt (p : ProbeCfg d C) (k : ObsKind d) (G : Grid d n)
    (z : Cell d n → Tone d) (y : E d) : ℝ :=
  match k with
  | .gram i j =>
    p.w y * dot (G.tensor z i p.g y) (G.tensor z j p.h y) -
    (if i = j then p.w y * (Real.sqrt (jac p.g y) * G.wave z 0 (p.g y)) *
                            (Real.sqrt (jac p.h y) * G.wave z 0 (p.h y)) else 0)
  | .weak i l => p.w y * G.tensor z i p.g y l
  | .mass => (G.wave z 0 y)^2

def obs (p : ProbeCfg d C) (k : ObsKind d) (G : Grid d n)
    (z : Cell d n → Tone d) : ℝ := ∫ y, pt p k G z y

def centerPt (G : Grid d n) (k : ObsKind d) (y : E d) : ℝ :=
  match k with
  | .mass => G.amp ^ 2 / 4 * ∑ j, G.bump j y ^ 2
  | _ => 0

def centerObs (G : Grid d n) (k : ObsKind d) : ℝ := ∫ y, centerPt G k y

def sample {Ω : Type} (u : Ω → Tone d) (z : Cell d n → Ω) :
    Cell d n → Tone d := fun i => u (z i)

def waveRadius (x : E d) (r C : ℝ) := ‖x‖ + r + C + 1
def baseMass (d : ℕ) (β : ℝ) : ℝ := volume.real (ball (0:E d) β)
def capVol (d : ℕ) (R : ℝ) : ℝ := volume.real (closedBall (0:E d) R)

def Influence (d : ℕ) : Prop :=
  ∀ (x : E d) (r β a L C : ℝ), 0 < r → 0 < β → 0 < a → 1 ≤ L → 1 ≤ C →
    ∃ b : ℝ, 0 < b ∧ ∀ {n : ℕ} {G : Grid d n}, GridData x r β a L G →
    ∀ (p : ProbeCfg d C) (k : ObsKind d) (z z' : Cell d n → Tone d),
      (∀ i, Valid n (z i)) → (∀ i, Valid n (z' i)) →
      ∀ i, (∀ j, j ≠ i → z j = z' j) →
        |obs p k G z - obs p k G z'| ≤ b * (wh n ^ (16*d))⁻¹

def Expected (d : ℕ) : Prop :=
  ∀ (x : E d) (r β a L C ε : ℝ), 0 < r → 0 < β → 0 < a → 1 ≤ L → 1 ≤ C → 0 < ε →
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {G : Grid d n} {Ω : Type} [Fintype Ω] [Nonempty Ω] {u : Ω → Tone d},
      GridData x r β a L G → ToneLaw n C η u →
      ∀ (p : ProbeCfg d C) (k : ObsKind d),
        |avg (fun z => obs p k G (sample u z)) - centerObs G k| ≤ ε

def Transfer (d : ℕ) : Prop :=
  ∀ (x : E d) (r β a L C ε : ℝ), 0 < r → 0 < β → 0 < a → 1 ≤ L → 1 ≤ C → 0 < ε →
    ∀ᶠ n : ℕ in atTop,
    ∀ {G : Grid d n}, GridData x r β a L G →
      ∀ (z : Cell d n → Tone d), (∀ i, Valid n (z i)) →
      ∀ (p q : ProbeCfg d C), probeClose p q (waveRadius x r C) n →
        ∀ k : ObsKind d, |obs p k G z - obs q k G z| ≤ ε

def GridPick (d : ℕ) : Prop :=
  ∀ (x : E d) (r β a L C ε : ℝ), 0 < r → 0 < β → 0 < a → 1 ≤ L → 1 ≤ C → 0 < ε →
    ∀ᶠ n : ℕ in atTop,
    ∀ G : Grid d n, GridData x r β a L G →
      ∃ z : Cell d n → Tone d, (∀ i, Valid n (z i)) ∧
        ∀ (p : ProbeCfg d C) (k : ObsKind d), |obs p k G z - centerObs G k| ≤ ε

end HTFamily

