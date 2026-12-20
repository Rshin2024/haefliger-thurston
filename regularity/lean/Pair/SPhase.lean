import Pair.SBase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Conditional phase averages retain the frequency variable of the test. -/
noncomputable section
namespace HTPair.S
open MeasureTheory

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

variable {d : Shape} {n : ℕ} {α : Type}

private def sPhaseTone (q : α → Freq d) (k : Fin n) (a : α × Fin d.p × Fin 4) : Tone d :=
  ⟨a.2.1, unit d (q a.1), band n k.val * ‖(q a.1).val‖, sAngle a.2.2, k.val, q a.1⟩

private lemma sPhaseValid (q : α → Freq d) (k : Fin n) (a : α × Fin d.p × Fin 4) :
    Valid n (sPhaseTone q k a) := by
  obtain ⟨hw₁, hw₂⟩ := norm_freq (q a.1)
  have hn : 0 ≤ band n k.val := by unfold band wh; positivity
  have lo := le_mul_of_one_le_right hn hw₁
  have hi : band n k.val * ‖(q a.1).val‖ ≤ 2 * band n k.val :=
    (mul_le_mul_of_nonneg_left hw₂ hn).trans_eq (mul_comm _ _)
  refine ⟨?_, le_trans ?_ lo, le_trans hi ?_, k.isLt, lo, hi, rfl, rfl⟩
  · change ‖unit d (q a.1)‖ = 1
    rw [unit, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (zero_lt_one.trans_le hw₁).ne']
  · exact le_mul_of_one_le_right (by unfold wh; positivity)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  · have hk : wh k.val ≤ wh n := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) k.isLt.le
    calc
      _ ≤ 2 * (wh n ^ 10 * wh n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hk (by unfold wh; positivity)) (by norm_num)
      _ = 2 * wh n ^ 11 := by rw [← pow_succ]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by unfold wh; positivity)

private lemma sPhaseArg (L : ℝ) (q : Freq d) (z : E d) :
    L * ‖q.val‖ * inner ℝ (unit d q) z = inner ℝ q.val (L • z) := by
  rw [unit, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_assoc L ‖q.val‖,
    mul_inv_cancel₀ (zero_lt_one.trans_le (norm_freq q).1).ne', mul_one]

variable [Fintype α]

private lemma sPhaseZero (q : α → Freq d) (k : Fin n) (i : Fin d.p) (y : E d)
    (F : Freq d → ℝ) :
    avg (fun a => (sPhaseTone q k a).eval i y * F (sPhaseTone q k a).q) = 0 := by
  unfold avg
  rw [Fintype.sum_prod_type]
  refine div_eq_zero_iff.mpr (.inl (Finset.sum_eq_zero fun a _ => ?_))
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : i = j <;>
    simp [sPhaseTone, Tone.eval, hj, ← Finset.sum_mul, sPhaseMean]

/-- The two factors at a common sample carry the same frequency and the same phase. -/
private lemma sPhaseCov (q : α → Freq d) (k : Fin n) (i : Fin d.p) (x y : E d)
    (F : Freq d → ℝ) :
    avg (fun a => (sPhaseTone q k a).eval i x * (sPhaseTone q k a).eval i y *
      F (sPhaseTone q k a).q) =
    (2 * (d.p : ℝ))⁻¹ *
      avg (fun a => Real.cos (inner ℝ (q a).val (band n k.val • (x-y))) * F (q a)) := by
  have hs : ∀ u : α, (∑ b : Fin d.p × Fin 4,
      (sPhaseTone q k (u,b)).eval i x * (sPhaseTone q k (u,b)).eval i y *
        F (sPhaseTone q k (u,b)).q) =
      2 * (Real.cos (inner ℝ (q u).val (band n k.val • (x-y))) * F (q u)) := by
    intro u
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [sPhaseTone, Tone.eval, ← Finset.sum_mul, sPhasePair]
      rw [← mul_sub, ← inner_sub_right, sPhaseArg, mul_assoc]
    · intro j _ hj
      simp [sPhaseTone, Tone.eval, Ne.symm hj]
    · simp
  unfold avg
  rw [Fintype.sum_prod_type]
  simp_rw [hs]
  rw [← Finset.mul_sum]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat,
    div_eq_mul_inv, mul_inv_rev]
  ring

theorem phase_law {d : Shape} {n : ℕ} {C η : ℝ} {α : Type} [Fintype α] [Nonempty α]
    (q : α → Freq d) (he : 0 < η) (hf : Empirical q n C η) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (u : Fin n → Ω → Tone d),
      ToneLaw n C η u := by
  refine ⟨α × Fin d.p × Fin 4, inferInstance, inferInstance, sPhaseTone q,
    sPhaseValid q, fun _ _ => rfl, sPhaseZero q, ?_⟩
  intro i x y hxy F hF hLip
  have ht := hf x y hxy F (fun k => ⟨hF k, hLip k⟩)
  have h₂ : (1:ℝ) ≤ 2 * d.p := by norm_num [Shape.p]
  have hi := inv_pos.mpr (zero_lt_one.trans_le h₂)
  simp_rw [sPhaseCov, mul_assoc ((2*(d.p:ℝ))⁻¹), ← mul_sub, abs_mul, abs_of_pos hi]
  rw [avg, ← Finset.mul_sum, mul_div_assoc, ← div_eq_inv_mul]
  exact (div_le_div_of_nonneg_right ht (zero_le_one.trans h₂)).trans (div_le_self he.le h₂)

end HTPair.S
