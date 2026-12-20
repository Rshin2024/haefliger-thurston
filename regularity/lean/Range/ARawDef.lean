import Range.APhaseDef

/-! One coordinate of a grid address, with separate lower and upper endpoint ramps. -/
noncomputable section
namespace HTRange.A

variable {d B L J : ℕ}

def digit (B j x : ℕ) : ℕ := (x / B^j) % B

def phase (B j x : ℕ) : ℝ := ((x % B^j : ℕ) : ℝ) / (B : ℝ)^j

def raw (P : Path d B L J) : ℕ → ℕ → (Fin d → ℝ) × ℝ
  | 0, _ => 0
  | j+1, x => P.val (digit B j x) (phase B j x)

def ramp (B j x : ℕ) : ℝ := max 0 (1 - 4 * (B : ℝ) * x / (B : ℝ)^j)

def read (P : Path d B L J) (m j x : ℕ) : (Fin d → ℝ) × ℝ :=
  (fun i => (raw P j x).1 i -
    (if i.val = 0 then 4 * ramp B j x + 8 * ramp B j (B^m - x) else 0),
    (raw P j x).2)

def stepCost (P : Path d B L J) : ℝ := (P.lip.choose + 48) * (B : ℝ)

lemma ramp_nonneg (B j x : ℕ) : 0 ≤ ramp B j x := le_max_left _ _

lemma ramp_le_one (B j x : ℕ) : ramp B j x ≤ 1 := by
  unfold ramp
  exact max_le zero_le_one (sub_le_self _ (by positivity))

lemma raw_bounds (P : Path d B L J) (j x : ℕ) :
    (∀ i, 0 ≤ (raw P j x).1 i ∧ (raw P j x).1 i ≤ 2) ∧
    0 ≤ (raw P j x).2 ∧ (raw P j x).2 ≤ 2 := by
  cases j with
  | zero => simp [raw]
  | succ j => exact P.bounds _ _

end HTRange.A
