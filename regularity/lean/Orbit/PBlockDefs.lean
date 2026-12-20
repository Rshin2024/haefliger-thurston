import Orbit.PDefs

/-! Bounds before and after taking the scalar observations. -/
namespace HTOrbit.P
open Metric Filter MeasureTheory

noncomputable section
variable {d : Shape} {n J : ℕ} {G : Grid d n} {C : ℝ}

def core (x : E d) (r C : ℝ) := ‖x‖ + r + C + 1

def point (p : ProbeCfg G C J) (k : ObsKind d) (z : Cell d n → Tone d) (y : E d) : ℝ :=
  match k with
  | .gram i j => G.read z i p.g p.W y * G.read z j p.h p.V y
  | .weak i => p.w y * G.read z i p.g p.W y

theorem obs_eq (p : ProbeCfg G C J) (k : ObsKind d) (z : Cell d n → Tone d) :
    obs p k z = ∫ y, point p k z y := by cases k <;> rfl

def BlockBound (d : Shape) : Prop :=
  ∀ (a C : ℝ), 0 < a → 1 ≤ C → ∃ K : ℝ, 1 ≤ K ∧
    ∀ {n J : ℕ} {G : Grid d n} {x : E d} {r β L : ℝ}, GridData x r β a L G →
    ∀ {g : D d} {W : Weight d}, ctrl C g → Form G C J W →
    ∀ {z : Cell d n → Tone d}, (∀ i, Valid n (z i)) →
    ∀ (i : Fin d.p) (y : E d),
      ‖G.read z i g W y‖ ≤ K ∧ (core x r C < ‖y‖ → G.read z i g W y = 0)

def BlockClose (d : Shape) : Prop :=
  ∀ (x : E d) (r β a L C : ℝ) (J : ℕ) (ε : ℝ),
    0 < r → 0 < β → 0 < a → 1 ≤ L → 1 ≤ C → 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {G : Grid d n}, GridData x r β a L G →
      ∀ {g g' : D d} {W W' : Weight d},
      ctrl C g → ctrl C g' → Form G C J W → Form G C J W' →
      actorClose g g' (radius x r C) n → maskClose W W' (radius x r C) n δ →
      ∀ {z : Cell d n → Tone d}, (∀ t, Valid n (z t)) → ∀ (i : Fin d.p),
      ∀ y ∈ closedBall (0:E d) (core x r C),
        ‖G.read z i g W y - G.read z i g' W' y‖ ≤ ε

def Envelope (d : Shape) : Prop :=
  ∀ (a C : ℝ), 0 < a → 1 ≤ C → ∃ K : ℝ, 1 ≤ K ∧
    ∀ {n J : ℕ} {G : Grid d n} {x : E d} {r β L : ℝ}, GridData x r β a L G →
    ∀ (p : ProbeCfg G C J) (k : ObsKind d),
    ∀ {z : Cell d n → Tone d}, (∀ i, Valid n (z i)) →
    ∀ y, |point p k z y| ≤ K ∧ (core x r C < ‖y‖ → point p k z y = 0)

def PointClose (d : Shape) : Prop :=
  ∀ (x : E d) (r β a L C : ℝ) (J : ℕ) (ε : ℝ),
    0 < r → 0 < β → 0 < a → 1 ≤ L → 1 ≤ C → 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {G : Grid d n}, GridData x r β a L G →
      ∀ z : Cell d n → Tone d, (∀ i, Valid n (z i)) →
      ∀ p q : ProbeCfg G C J, close p q (radius x r C) δ →
      ∀ k : ObsKind d, ∀ y ∈ closedBall (0:E d) (core x r C),
        |point p k z y - point q k z y| ≤ ε

def Integrals (d : Shape) : Prop :=
  ∀ {x : E d} {r β a L C : ℝ}, 1 ≤ L → 1 ≤ C →
    ∀ {n J : ℕ} {G : Grid d n}, GridData x r β a L G →
    ∀ (p : ProbeCfg G C J) (k : ObsKind d),
    ∀ {z : Cell d n → Tone d}, (∀ i, Valid n (z i)) → Integrable (point p k z)

end
end HTOrbit.P
