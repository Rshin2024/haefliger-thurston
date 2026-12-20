import FinishEuclidean

/-! Transfer the ordinary induction step to all finite-dimensional
real normed spaces, retaining the lower-degree assumptions only. -/
noncomputable section
namespace HaefligerThurston.Finish
open Fourier Fourier.Tower Paths
open Smooth ThinArray
open Placement.Linear (slots family ordinary linearMap axis evaluate Below Relabel)
open Placement.Linear.Initial (homothety)
open Placement.Linear.Initial.One (weight rows slot_formula compression)
open scoped Classical Diagram
variable {ι D H : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q Unit}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a Unit)

open Module

lemma transport {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
    (h : Subsingleton ((ordinary F).complex.H n)) :
    Subsingleton ((ordinary E).complex.H n) := by
  apply ((ordinary E).complex.vanishes n).mpr
  intro x hx
  have y := (linearMap e).chain.onCycles n hx
  have v := ((ordinary F).complex.vanishes n).mp h y
  have u := (linearMap e.symm).chain.onBounds n v
  change (linearMap e.symm).linear ((linearMap e).linear x) ∈ _ at u
  rwa [Placement.Linear.linear_restore] at u

theorem ordinary_step (p : ℕ) (_hp : 0<p) (w : Paths.Array.Prior (p+1)) :
    Paths.Array.Ordinary (p+1) := by
  intro E _ _ _ h
  let k := finrank ℝ E
  have u : 0<k := (Nat.succ_pos p).trans_le h
  let _ : NeZero k := ⟨u.ne'⟩
  let l : E ≃L[ℝ] Space (Fin k) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace,Fintype.card_fin])
  let e : Space (Fin k) ≃L[ℝ] ℝ × Space (Fin (k-1)) × Space (Fin 0) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp only [finrank_prod,finrank_euclideanSpace,Fintype.card_fin,Module.finrank_self]
      omega)
  have d : p+1 ≤ Fintype.card (Fin k) := by rw [Fintype.card_fin];exact h
  exact transport l (euclidean e d (w.receipt e d))

end HaefligerThurston.Finish
