import FinishThin

/-! Closing the two induction steps in all finite dimensions. -/
noncomputable section
namespace HaefligerThurston.Finish
open Smooth ThinArray Module
open Placement.Linear (ordinary family)
open Placement.Linear.Initial (Stage)

theorem tail_step (n : ℕ) (_hn : 0<n) (P : Paths.Array.Prior (n+1))
    (_o : Paths.Array.Ordinary (n+1)) : Paths.Array.TailComparison (n+1) := by
  intro D H _ _ _ _ _ _ h β z
  obtain ⟨α,γ,T,y,he⟩ := Stage.lift z
  let k := finrank ℝ ((ℝ × D) × H)
  have u : 0<k := (Nat.succ_pos n).trans_le h
  let _ : NeZero k := ⟨u.ne'⟩
  let e : ((ℝ × D) × H) ≃L[ℝ] Space (Fin k) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace,Fintype.card_fin])
  have d : n+1 ≤ Fintype.card (Fin k) := by rw [Fintype.card_fin];exact h
  exact thin T e d P y z he

theorem through (n : ℕ) : Paths.Array.Ordinary (n+1) ∧ Paths.Array.Range (n+1) :=
  Paths.Array.both ordinary_step tail_step n

theorem ordinary_all (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) (hk : 0<k) (h : k ≤ finrank ℝ E) :
    Subsingleton ((ordinary E).complex.H k) := by
  cases k with
  | zero => exact False.elim ((lt_irrefl 0) hk)
  | succ k => exact (through k).1 E h

end HaefligerThurston.Finish
