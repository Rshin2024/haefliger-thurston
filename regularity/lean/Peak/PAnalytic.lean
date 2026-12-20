import Peak.PDefs

/-! The first two majorants and the tensor contribution of one cell. -/
noncomputable section
namespace Peak.P
open Metric Filter MeasureTheory
variable {d : Shape} {n J : ℕ} {G : Grid d n} {C : ℝ}

abbrev Block (d : Shape) := Tensor d × ℝ × ℝ

def pkt (a b w c : ℝ) (A : Matrix d) (θ : E d) : Block d :=
  (fun l => (a*b*w*c) * ampT A θ l,
   a*b*w*A.det * ‖dual (trans A θ)‖ ^ d.d,
   (a*b)^2 * w * c^2 * A.det^2 * ‖dual (trans A θ)‖ ^ (2*d.d))

def PacketBounds (d : Shape) : Prop :=
  ∀ (a C : ℝ), 0 < a → 1 ≤ C →
    (∃ K : ℝ, 1 ≤ K ∧ ∀ {b w c : ℝ} {A : Matrix d} {θ : E d},
      |b| ≤ 1 → |w| ≤ C → |c| ≤ 1 → MatOK C A → ‖θ‖ = 1 → ‖pkt a b w c A θ‖ ≤ K) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ {b w c b' w' c' : ℝ} {A A' : Matrix d} {θ : E d},
      |b| ≤ 1 → |w| ≤ C → |c| ≤ 1 → MatOK C A → ‖θ‖ = 1 →
      |b'| ≤ 1 → |w'| ≤ C → |c'| ≤ 1 → MatOK C A' →
      |b-b'| ≤ δ → |w-w'| ≤ δ → |c-c'| ≤ δ → ‖A-A'‖ ≤ δ →
      ‖pkt a b w c A θ - pkt a b' w' c' A' θ‖ ≤ ε

def core (x : E d) (r C : ℝ) := ‖x‖ + r + C + 1

def InputClose (d : Shape) : Prop :=
  ∀ (x : E d) (r β a L C : ℝ) (J : ℕ) (ε : ℝ),
    0 < r → 0 < β → 0 < a → 1 ≤ L → 1 ≤ C → 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {G : Grid d n}, GridData x r β a L G →
      ∀ {g g' : D d} {W W' : Weight d},
      ctrl C g → ctrl C g' → Form G C J W → Form G C J W' →
      actorClose g g' (radius x r C) n → maskClose W W' (radius x r C) n δ →
      ∀ {t : Tone d}, Valid n t → ∀ (q : Cell d n) (i : Fin d.p),
      ∀ y ∈ closedBall (0:E d) (core x r C),
        |G.bump q (g y)-G.bump q (g' y)| ≤ ε ∧
        |W t.band (g y)-W' t.band (g' y)| ≤ ε ∧
        |t.eval i (g y)-t.eval i (g' y)| ≤ ε ∧
        ‖fderiv ℝ (g:E d→E d) y - fderiv ℝ (g':E d→E d) y‖ ≤ ε

def block (G : Grid d n) (z : Cell d n → Tone d) (i : Fin d.p)
    (g : D d) (W : Weight d) (y : E d) : Block d :=
  (G.probe z i g W y,
   ∑ q, G.firstCell q (z q) g W y,
   ∑ q, G.secondCell q (z q) i g W y)

def point (p : ProbeCfg G C J) (k : ObsKind d) (z : Cell d n → Tone d) (y : E d) : ℝ :=
  match k with
  | .gram i j => dot (G.probe z i p.g p.W y) (G.probe z j p.h p.V y)
  | .first => ∑ q, G.firstCell q (z q) p.g p.W y
  | .second i => ∑ q, G.secondCell q (z q) i p.g p.W y

theorem obs_eq (p : ProbeCfg G C J) (k : ObsKind d) (z : Cell d n → Tone d) :
    obs p k z = ∫ y, point p k z y := by cases k <;> rfl

theorem form_abs {W : Weight d} (h : Form G C J W) (k : ℕ) (x : E d) : |W k x| ≤ C := by
  obtain ⟨_,_,_,hb,_,eq⟩ := h
  rw [eq]
  exact hb _

end Peak.P
