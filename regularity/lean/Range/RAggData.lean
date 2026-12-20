import Range.PDescent
import Range.RNative
import Range.RAggBase

/-! Local word operators before summing a common mesh over each flag. -/
noncomputable section
namespace HTRange.R
open FiniteOrderTools.AffinePlot

variable {p B : ℕ}

structure WordEval (S : System p B) (ρ : ℝ) where
  eval : ∀ {h k : ℕ} (α : Flag p B h),
    (Fin (k+1) → Point (p+1)) → (S.D α.first).A →+ S.Y.A
  grade : ∀ {h k m : ℕ} (α : Flag p B h) (v : Fin (k+1) → Point (p+1)),
    h ≤ p → k ≤ p → Supported α v → Narrow ρ v →
    ∀ {x : (S.D α.first).A}, x ∈ (S.D α.first).grade m →
      eval α v x ∈ S.Y.grade (m+k)
  zero_d : ∀ {h m : ℕ} (α : Flag p B h) (v : Fin 1 → Point (p+1)),
    h ≤ p → Supported α v → Narrow ρ v →
    ∀ {x : (S.D α.first).A}, x ∈ (S.D α.first).grade m →
      S.Y.d (eval α v x) = eval α v ((S.D α.first).d x)
  succ_d : ∀ {h k m : ℕ} (α : Flag p B h) (v : Fin (k+2) → Point (p+1)),
    h ≤ p → k+1 ≤ p → Supported α v → Narrow ρ v →
    ∀ {x : (S.D α.first).A}, x ∈ (S.D α.first).grade m →
      S.Y.d (eval α v x) =
        (∑ i : Fin (k+2), (-1:ℤ)^i.val • eval α (v ∘ i.succAbove) x) +
        (-1:ℤ)^(k+1) • eval α v ((S.D α.first).d x)
  natural : ∀ {h k m : ℕ} (α : Flag p B (h+1)) (j : Fin (h+2))
    (v : Fin (k+1) → Point (p+1)), h+1 ≤ p → k ≤ p →
    Supported (α.face j) v → Narrow ρ v →
    ∀ {x : (S.D α.first).A}, x ∈ (S.D α.first).grade m →
      eval α v x = eval (α.face j) v ((S.push (α.front j)).linear x)
  mixed : ∀ {h k m : ℕ} (α : Flag p B h) (v : Fin (k+1) → Point (p+1)),
    h ≤ p → k ≤ p → Supported α v → Narrow ρ v →
    ∀ {x : (S.D α.first).A}, m+k ≤ p → x ∈ (S.D α.first).grade m →
      x ∈ S.mixed α.first → eval α v x = 0

end HTRange.R
