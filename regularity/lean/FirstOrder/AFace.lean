import FirstOrder.APlace

/-! Recover the extension of a fitted row and restrict its family of
certificates along vertex maps without increasing the chosen cost. -/

noncomputable section
namespace HTFirst.A
open FiniteTransport

variable {n k m : ℕ} {P : ℝ}

theorem Fit.extends_self {x : Row n k} (h : Fit P x) :
    ∃ F, Extends P x F := by
  simpa only [FiniteTransport.identity] using h k le_rfl id

theorem Fit.take {x : Row n k} (h : Fit P x) (hm : m ≤ k)
    (v : Fin (m+1) → Fin (k+1)) : Fit P (FiniteTransport.take v x) := by
  intro l hl w
  rw [← FiniteTransport.composite]
  exact h l (hl.trans hm) (v ∘ w)

theorem Fit.face {x : Row n (k+1)} (h : Fit P x) (j : Fin (k+2)) :
    Fit P (FiniteTransport.take j.succAbove x) :=
  h.take (Nat.le_succ k) j.succAbove

end HTFirst.A
