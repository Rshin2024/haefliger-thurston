import Peak.PActorInterface
import Peak.WGridInterface
import Peak.WObs

/-! Simultaneous selection for all actor pairs and all finite mask templates. -/
noncomputable section
namespace Peak
open Filter MeasureTheory

variable {d : Shape} {n J : ℕ} {G : Grid d n} {C : ℝ}

structure ProbeCfg {d : Shape} {n : ℕ} (G : Grid d n) (C : ℝ) (J : ℕ) where
  g : D d
  h : D d
  W : Weight d
  V : Weight d
  cg : ctrl C g
  ch : ctrl C h
  cW : Form G C J W
  cV : Form G C J V

inductive ObsKind (d : Shape)
  | gram (i j : Fin d.p)
  | first
  | second (i : Fin d.p)
  deriving Fintype, DecidableEq

def obs (p : ProbeCfg G C J) (k : ObsKind d) (z : Cell d n → Tone d) : ℝ :=
  match k with
  | .gram i j => G.gram z i j p.g p.h p.W p.V
  | .first => G.first z p.g p.W
  | .second i => G.second z i p.g p.W

def sample {Ω : Type} (u : Ω → Tone d) (y : Cell d n → Ω) : Cell d n → Tone d :=
  fun i => u (y i)

def Selection (d : Shape) : Prop :=
  ∀ (x : E d) (r β a L C : ℝ) (J : ℕ) (ε : ℝ),
    0 < r → 0 < β → 0 < a → 1 ≤ L → 1 ≤ C → 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ {G : Grid d n} {Ω : Type} [Fintype Ω] [Nonempty Ω] {u : Ω → Tone d},
      GridData x r β a L G → (∀ b, Valid n (u b)) →
      ∃ z : Cell d n → Tone d, (∀ i, Valid n (z i)) ∧
        ∀ (p : ProbeCfg G C J) (k : ObsKind d),
          |obs p k z - avg (fun y => obs p k (sample u y))| ≤ ε

end Peak
