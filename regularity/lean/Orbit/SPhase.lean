import Orbit.SBase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Uniform colors and four phases give a conditional tone law in each frequency band. -/
noncomputable section
namespace HTOrbit.S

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

private def sPhaseTone (w : I d → α → E d)
    (k : Fin n) (a : α × Fin d.p × Fin 4) : Tone d :=
  ⟨a.2.1, dir (w a.2.1 a.1), band n k.val * ‖w a.2.1 a.1‖, sAngle a.2.2, k.val⟩

private lemma sPhaseValid (w : I d → α → E d)
    (hw : ∀ i a, 1 ≤ ‖w i a‖ ∧ ‖w i a‖ ≤ 2)
    (k : Fin n) (a : α × Fin d.p × Fin 4) :
    Valid n (sPhaseTone w k a) := by
  obtain ⟨hw₁, hw₂⟩ := hw a.2.1 a.1
  have hn : 0 ≤ band n k.val := by unfold band wh; positivity
  have lo := le_mul_of_one_le_right hn hw₁
  have hi : band n k.val * ‖w a.2.1 a.1‖ ≤ 2 * band n k.val :=
    (mul_le_mul_of_nonneg_left hw₂ hn).trans_eq (mul_comm _ _)
  refine ⟨?_, le_trans ?_ lo, le_trans hi ?_, k.isLt, lo, hi⟩
  · change ‖dir (w a.2.1 a.1)‖ = 1
    rw [dir, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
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

private lemma sPhaseArg (L : ℝ) (v z : E d) (hv : 1 ≤ ‖v‖) :
    L * ‖v‖ * inner ℝ (dir v) z = L * inner ℝ v z := by
  rw [dir, real_inner_smul_left, ← mul_assoc, mul_assoc L ‖v‖,
    mul_inv_cancel₀ (zero_lt_one.trans_le hv).ne', mul_one]

variable [Fintype α]

private lemma sPhaseZero (w : I d → α → E d)
    (k : Fin n) (i : Fin d.p) (y : E d) :
    avg (fun a => (sPhaseTone w k a).eval i y) = 0 := by
  unfold avg
  rw [Fintype.sum_prod_type]
  refine div_eq_zero_iff.mpr (.inl (Finset.sum_eq_zero fun a _ => ?_))
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : i = j <;> simp [sPhaseTone, Tone.eval, hj, sPhaseMean]

/-- At a fixed color the covariance is its Fourier average with weight 1/(2p). -/
private lemma sPhaseCov (w : I d → α → E d) (hw : ∀ i a, 1 ≤ ‖w i a‖)
    (k : Fin n) (i : Fin d.p) (x y : E d) :
    avg (fun a => (sPhaseTone w k a).eval i x * (sPhaseTone w k a).eval i y) =
    avg (fun u => Real.cos (band n k.val * inner ℝ (w i u) (x-y))) /
      (2 * (d.p : ℝ)) := by
  have hs : ∀ u : α, (∑ b : Fin d.p × Fin 4,
      (sPhaseTone w k (u,b)).eval i x * (sPhaseTone w k (u,b)).eval i y) =
      2 * Real.cos (band n k.val * inner ℝ (w i u) (x-y)) := by
    intro u
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [sPhaseTone, Tone.eval, sPhasePair]
      rw [← mul_sub, ← inner_sub_right, sPhaseArg _ _ _ (hw i u)]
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

private lemma sPhaseMixed (w : I d → α → E d)
    (k : Fin n) {i j : Fin d.p} (hij : i ≠ j) (x y : E d) :
    avg (fun a => (sPhaseTone w k a).eval i x * (sPhaseTone w k a).eval j y) = 0 := by
  unfold avg
  refine div_eq_zero_iff.mpr (.inl (Finset.sum_eq_zero fun a _ => ?_))
  by_cases h : i = a.2.1
  · have h' : j ≠ a.2.1 := by rw [← h]; exact Ne.symm hij
    simp [sPhaseTone, Tone.eval, h']
  · simp [sPhaseTone, Tone.eval, h]

theorem phase_law {d : Shape} {n : ℕ} {C η : ℝ} {α : Type} [Fintype α] [Nonempty α]
    (w : I d → α → E d) (he : 0 < η)
    (hv : ∀ i a, 1 ≤ ‖w i a‖ ∧ ‖w i a‖ ≤ 2 ∧ ‖dir (w i a) - basis i‖ ≤ η)
    (hf : Far C η n w) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (u : Fin n → Ω → Tone d),
      ToneLaw n C η u := by
  have hw := fun i a => (hv i a).1
  have h₂ : (1:ℝ) ≤ 2 * d.p := by
    have hp' : (2:ℝ) ≤ d.p := by exact_mod_cast d.hp
    linarith
  have hpos := zero_lt_one.trans_le h₂
  refine ⟨α × Fin d.p × Fin 4, inferInstance, inferInstance, sPhaseTone w,
    sPhaseValid w (fun i a => ⟨hw i a, (hv i a).2.1⟩), fun _ _ => rfl, sPhaseZero w,
    ?_, fun _ a => (hv a.2.1 a.1).2.2, ?_⟩
  · intro k i y
    have hn : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simpa [sq, avg, hn] using sPhaseCov w hw k i y y
  · intro i j x y hxy
    by_cases hij : i = j
    · subst j
      rw [dist_eq_norm] at hxy ⊢
      refine le_trans ?_ (hf i (x-y) hxy)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro k _
      split
      · rw [sPhaseCov w hw k i x y, abs_div, abs_of_pos hpos]
        exact div_le_self (abs_nonneg _) h₂
      · exact le_rfl
    · simp_rw [fun k => sPhaseMixed w k hij x y]
      simpa [avg] using he.le

end HTOrbit.S
