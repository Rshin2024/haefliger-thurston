import Range.Address

/-! One real phase moves a private digit and its share of the common digit. -/
noncomputable section
namespace HTRange.A

structure Path (d B L J : ℕ) where
  val : ℕ → ℝ → (Fin d → ℝ) × ℝ
  start : val 0 0 = 0
  first : ∀ (i : ℕ) {s : ℝ}, s ≤ 1/4 → val i s = val i 0
  last : ∀ (i : ℕ) {s : ℝ}, 3/4 ≤ s → val i s = val i 1
  seam : ∀ (i : ℕ), i < B → val i 1 = val ((i+1)%B) 0
  bounds : ∀ (i : ℕ) (t : ℝ),
    (∀ l, 0 ≤ (val i t).1 l ∧ (val i t).1 l ≤ 2) ∧
    0 ≤ (val i t).2 ∧ (val i t).2 ≤ 2
  sep : ∀ (i j : ℕ), i < B → j < B → i ≠ j → ∀ t : ℝ,
    (∃ l, 1/(4*L:ℝ) ≤ |(val i t).1 l - (val j t).1 l|) ∨
    1/(4*J:ℝ) ≤ |(val i t).2 - (val j t).2|
  lip : ∃ K : ℝ, 0 < K ∧ ∀ (i : ℕ) (s t : ℝ),
    (∀ l, |(val i s).1 l - (val i t).1 l| ≤ K * |s-t|) ∧
    |(val i s).2 - (val i t).2| ≤ K * |s-t|

end HTRange.A
