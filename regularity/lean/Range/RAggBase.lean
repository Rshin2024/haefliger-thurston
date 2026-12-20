import FiniteDirect.AffinePlotSimplex

/-! The common diameter condition on a parameter word. -/
namespace HTRange.R
open FiniteOrderTools.AffinePlot

variable {p k : ℕ} {ρ : ℝ}

def Narrow (ρ : ℝ) (v : Fin (k+1) → Point (p+1)) : Prop :=
  ∀ i j, dist (v i).val (v j).val ≤ ρ

theorem Narrow.face {v : Fin (k+2) → Point (p+1)} (ht : Narrow ρ v)
    (i : Fin (k+2)) : Narrow ρ (v ∘ i.succAbove) :=
  fun a b => ht (i.succAbove a) (i.succAbove b)

theorem Narrow.one (v : Fin 1 → Point (p+1)) (hρ : 0 ≤ ρ) : Narrow ρ v := by
  intro i j
  rw [show i = j by omega, dist_self]
  exact hρ

end HTRange.R
