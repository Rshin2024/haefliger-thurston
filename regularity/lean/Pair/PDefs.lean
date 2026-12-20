import Pair.PInterface

noncomputable section
namespace HTPair.P
open Metric MeasureTheory Filter
variable {d : Shape} {n J : ℕ} {G : Grid d n} {C : ℝ}

def FeatureClose (d : Shape) : Prop :=
  ∀ (J : ℕ) (C R L ε : ℝ), 1 ≤ C → 1 ≤ L → 0 < ε →
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ {G : Grid d n},
    (∀ y, |G.total y| ≤ 1) → (∀ y z, |G.total y - G.total z| ≤ L * wh n ^ 8 * dist y z) → ∀ (F F' : Fin J → D d),
    (∀ j, ctrl C (F j)) → (∀ j, ctrl C (F' j)) →
    (∀ j, actorClose (F j) (F' j) (R+C) n) →
    ∀ k, k < n → ∀ y ∈ closedBall (0:E d) R,
      ‖oldFeatures G F k y‖ ≤ A ∧ dist (oldFeatures G F k y) (oldFeatures G F' k y) ≤ ε

def maskClose (W V : Mask d) (R : ℝ) (n : ℕ) (δ : ℝ) : Prop :=
  ∀ k, k < n → ∀ y ∈ closedBall (0:E d) R, ∀ q, |W k y q - V k y q| ≤ δ

def close (p q : ProbeCfg G C J) (R δ : ℝ) : Prop :=
  actorClose p.g q.g R n ∧ actorClose p.h q.h R n ∧
  maskClose p.W q.W R n δ ∧ maskClose p.V q.V R n δ ∧ (∀ y ∈ closedBall (0:E d) R, |p.w y - q.w y| ≤ δ)

def probeNet (d : Shape) : Prop :=
  ∀ (J : ℕ) (C R L δ : ℝ), 1 ≤ C → 1 ≤ R → 1 ≤ L → 0 < δ →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ {G : Grid d n},
      (∀ y, |G.total y| ≤ 1) → (∀ y z, |G.total y - G.total z| ≤ L * wh n ^ 8 * dist y z) →
      ∃ S : Finset (ProbeCfg G C J),
        (S.card:ℝ) ≤ Real.exp (K * wh n ^ (6*d.n+1)) ∧
        ∀ p : ProbeCfg G C J, ∃ q ∈ S, close p q R δ

def radius (x : E d) (r C : ℝ) := ‖x‖ + r + C + C + 1

def Influence (d : Shape) : Prop :=
  ∀ (x : E d) (r β a L C : ℝ) (J : ℕ), 0 < r → 0 < β → 0 < a → 1 ≤ L → 1 ≤ C →
    ∃ b : ℝ, 0 < b ∧ ∀ {n : ℕ} {G : Grid d n}, GridData x r β a L G →
    ∀ (p : ProbeCfg G C J) (k : ObsKind d) (z z' : Cell d n → Tone d),
      (∀ i, Valid n (z i)) → (∀ i, Valid n (z' i)) →
      ∀ i, (∀ j, j ≠ i → z j = z' j) →
        |obs p k z - obs p k z'| ≤ b * (wh n ^ (8*d.n))⁻¹

def Transfer (d : Shape) : Prop :=
  ∀ (x : E d) (r β a L C : ℝ) (J : ℕ) (ε : ℝ),
    0 < r → 0 < β → 0 < a → 1 ≤ L → 1 ≤ C → 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {G : Grid d n}, GridData x r β a L G →
      ∀ z : Cell d n → Tone d, (∀ i, Valid n (z i)) →
      ∀ p q : ProbeCfg G C J, close p q (radius x r C) δ →
        ∀ k : ObsKind d, |obs p k z - obs q k z| ≤ ε

end HTPair.P
