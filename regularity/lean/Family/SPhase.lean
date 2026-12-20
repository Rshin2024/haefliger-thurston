import Family.SBase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Uniform color and four phases convert the Fourier comparison into a tone law. -/
noncomputable section
namespace HTFamily

private def sAngle (j : Fin 4) : ℝ :=
  if j = 0 then 0 else if j = 1 then Real.pi / 2 else
    if j = 2 then Real.pi else -(Real.pi / 2)

private lemma sPhaseMean (x : ℝ) : (∑ j, Real.cos (x + sAngle j)) = 0 := by
  rw [Fin.sum_univ_four]
  change Real.cos (x + 0) + Real.cos (x + Real.pi / 2) + Real.cos (x + Real.pi) +
    Real.cos (x + -(Real.pi / 2)) = 0
  rw [add_zero, Real.cos_add_pi_div_two, Real.cos_add_pi, ← sub_eq_add_neg x (Real.pi / 2),
    Real.cos_sub_pi_div_two]
  ring

private lemma sPhasePair (x y : ℝ) :
    (∑ j, Real.cos (x + sAngle j) * Real.cos (y + sAngle j)) = 2 * Real.cos (x - y) := by
  rw [Fin.sum_univ_four]
  change Real.cos (x + 0) * Real.cos (y + 0) +
    Real.cos (x + Real.pi / 2) * Real.cos (y + Real.pi / 2) +
    Real.cos (x + Real.pi) * Real.cos (y + Real.pi) +
    Real.cos (x + -(Real.pi / 2)) * Real.cos (y + -(Real.pi / 2)) = _
  rw [add_zero, add_zero, Real.cos_add_pi_div_two, Real.cos_add_pi_div_two,
    Real.cos_add_pi, Real.cos_add_pi, ← sub_eq_add_neg x (Real.pi / 2),
    ← sub_eq_add_neg y (Real.pi / 2),
    Real.cos_sub_pi_div_two, Real.cos_sub_pi_div_two, Real.cos_sub x y]
  ring

private def sPhaseTone {d : ℕ} {α : Type} (θ : α → SDir d) (ρ : α → ℝ)
    (a : α × Fin 2 × Fin 4) : Tone d :=
  ⟨a.2.1, (θ a.1).val, ρ a.1, sAngle a.2.2⟩

private lemma sPhaseCov {d : ℕ} {α : Type} [Fintype α] (θ : α → SDir d)
    (ρ : α → ℝ) (i : Fin 2) (x y : E d) (F : E d → ℝ) :
    avg (fun a => (sPhaseTone θ ρ a).eval i x * (sPhaseTone θ ρ a).eval i y *
      F (sPhaseTone θ ρ a).θ) =
    avg (fun u => Real.cos (ρ u * inner ℝ (θ u).val (x-y)) * F (θ u).val) / 4 := by
  have hs : ∀ u : α, (∑ b : Fin 2 × Fin 4,
      (sPhaseTone θ ρ (u,b)).eval i x * (sPhaseTone θ ρ (u,b)).eval i y *
        F (sPhaseTone θ ρ (u,b)).θ) =
      2 * (Real.cos (ρ u * inner ℝ (θ u).val (x-y)) * F (θ u).val) := by
    intro u
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases i <;> simp [sPhaseTone, Tone.eval, ← Finset.sum_mul, sPhasePair,
      inner_sub_right, mul_sub] <;> ring
  unfold avg
  rw [Fintype.sum_prod_type]
  simp_rw [hs]
  rw [← Finset.mul_sum]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat,
    div_eq_mul_inv, mul_inv_rev]
  ring

private lemma sPhasePlain {d : ℕ} {α : Type} [Fintype α] (θ : α → SDir d)
    (ρ : α → ℝ) (i : Fin 2) (x y : E d) :
    avg (fun a => (sPhaseTone θ ρ a).eval i x * (sPhaseTone θ ρ a).eval i y) =
    avg (fun u => Real.cos (ρ u * inner ℝ (θ u).val (x-y))) / 4 := by
  simpa only [mul_one] using sPhaseCov θ ρ i x y (fun _ => 1)

theorem s_phase_law {d n : ℕ} {C η : ℝ} {α : Type} [Fintype α] [Nonempty α]
    (θ : α → SDir d) (ρ : α → ℝ)
    (hv : ∀ b, wh n ^ 10 ≤ ρ b ∧ ρ b ≤ 4 * wh n ^ 11)
    (hd : ∀ A : Matrix d, MatOK C A → ∀ z : E d, ‖z‖ ≤ 1 →
      |avg (fun b => Real.cos (ρ b * inner ℝ (θ b).val z) * sameCost A (θ b).val)| ≤ η) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (u : Ω → Tone d), ToneLaw n C η u := by
  refine ⟨α × Fin 2 × Fin 4, inferInstance, inferInstance, sPhaseTone θ ρ,
    fun a => ⟨sDir_unit (θ a.1), (hv a.1).1, (hv a.1).2⟩, ?_, ?_, ?_, ?_⟩
  · intro i x F
    fin_cases i <;> simp [avg, Fintype.sum_prod_type, Fin.sum_univ_two, sPhaseTone,
      Tone.eval, ← Finset.sum_mul, sPhaseMean]
  · intro x
    simp only [sq]
    rw [sPhasePlain, sub_self]
    have hn : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [avg, hn]
  · intro i x y
    rw [sPhasePlain, sPhasePlain]
  · intro i A hA x y hxy
    rw [sPhaseCov, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    rw [dist_eq_norm] at hxy
    exact (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 4)).trans (hd A hA (x-y) hxy)

end HTFamily
