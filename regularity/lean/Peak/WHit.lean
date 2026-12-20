import Peak.WHitPoint
import Peak.WIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The exact identity-actor Gram expectation and a uniform finite-window
bound on the mass of any mask bounded by one. -/
noncomputable section
namespace Peak.GridData
open Metric MeasureTheory W

variable {d : Shape} {n : ℕ} {x : E d} {r β a L C η : ℝ} {G : Grid d n}
    {Ω : Type} [Fintype Ω] {u : Fin n → Ω → Tone d} {W : Weight d}

theorem mass_eq_integral_avg (hG : GridData x r β a L G)
    (hW : ∀ k, k < n → Continuous (W k)) :
    G.mass W = ∫ y, avg (fun k : Fin n =>
      G.amp^2 * (G.total y)^2 * W k.val y / (2*(d.p:ℝ))) :=
  avg_integral (fun (k : Fin n) y => G.amp^2 * (G.total y)^2 * W k.val y / (2*(d.p:ℝ)))
    (hG.mass_integrable hW)

theorem meanGram_id (hG : GridData x r β a L G) (hu : ToneLaw n C η u)
    (j i : Fin d.p) (hW : ∀ k, k < n → Continuous (W k)) :
    (∫ y, G.meanGram u j i 1 1 1 W y) = if i = j then G.mass W else 0 := by
  simp_rw [hG.meanGram_id_point hu]
  by_cases he : i = j
  · simp only [ite_eq_left he, hG.mass_eq_integral_avg hW]
  · simp [he]

theorem mass_nonneg (hG : GridData x r β a L G)
    (hn : ∀ k, k < n → ∀ y, 0 ≤ W k y) : 0 ≤ G.mass W := by
  unfold Grid.mass
  rw [hG.amp]
  apply avg_nonneg
  intro k
  apply integral_nonneg
  intro y
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (hn _ k.isLt y)) (by positivity)

theorem mass_bound (hG : GridData x r β a L G)
    (hW : ∀ k, k < n → Continuous (W k))
    (hb : ∀ k, k < n → ∀ y, |W k y| ≤ 1) :
    |G.mass W| ≤ volume.real (closedBall x r) * a^2 := by
  rw [hG.mass_eq_integral_avg hW]
  let f := fun (y : E d) => avg (fun k : Fin n =>
    G.amp^2 * (G.total y)^2 * W k.val y / (2*(d.p:ℝ)))
  have ho (y : E d) (hy : y ∉ closedBall x r) : f y = 0 := by
    simp [f, hG.total_out y hy, avg_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ho, ← Real.norm_eq_abs,
    mul_comm _ (a^2)]
  apply norm_setIntegral_le_of_norm_le_const (isCompact_closedBall x r).measure_lt_top
  intro y _
  rw [Real.norm_eq_abs]
  by_cases hn : n = 0
  · subst n
    simp [f, avg, sq_nonneg]
  let : NeZero n := ⟨hn⟩
  apply avg_abs
  intro k
  have hp : (1:ℝ) ≤ d.p := by exact_mod_cast (show 1 ≤ d.p from Nat.le_of_succ_le d.hp)
  have hd : (1:ℝ) ≤ 2 * d.p := by linarith
  have ht : G.total y ^ 2 ≤ 1 := pow_le_one₀ (hG.total_nonneg y) (hG.total_le y)
  rw [hG.amp, abs_div, abs_of_pos (zero_lt_one.trans_le hd), abs_mul,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  refine (div_le_self (by positivity) hd).trans ?_
  exact (mul_le_of_le_one_right (by positivity) (hb _ k.isLt y)).trans
    (mul_le_of_le_one_right (sq_nonneg _) ht)

end Peak.GridData
