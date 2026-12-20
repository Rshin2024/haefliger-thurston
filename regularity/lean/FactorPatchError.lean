import FactorPatch

/-!
# The top recurrence with explicit lower error terms
-/

noncomputable section
namespace HaefligerThurston.Factor

section Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem patch_step_error {P P' U V R S : E} {Q F : E →L[ℝ] E}
    {l ρ ψ ε : ℝ} (hl : 0 < l) (hl' : l ≤ 2) (hr : 0 ≤ ρ) (hp : |ψ| ≤ 1)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hf : ‖F‖ ≤ ε/2)
    (hq : ∀ v, ‖v‖ ≤ 2 * ‖Q v‖)
    (ht : Q U = l⁻¹ • P - ψ • V - R)
    (hs : P' = P + l • (ρ • V + F U + S)) :
    ‖P'‖ ≤ (1+ε)*‖P‖ + l * (ρ+ε)*‖V‖ + 2*(‖R‖ + ‖S‖) := by
  have hu : ‖U‖ ≤ 2 * (l⁻¹*‖P‖ + ‖V‖ + ‖R‖) := by
    apply (hq U).trans
    rw [ht]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (norm_sub_le ..).trans
    apply add_le_add_left
    apply (norm_sub_le ..).trans
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ l⁻¹), Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hp)
  have hf' : ‖F U‖ ≤ ε * (l⁻¹*‖P‖ + ‖V‖ + ‖R‖) := by
    apply (F.le_opNorm U).trans
    exact (mul_le_mul hf hu (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hs]
  apply (norm_add_le ..).trans
  rw [norm_smul, Real.norm_of_nonneg hl.le]
  have hh := (norm_add_le (ρ • V + F U) S).trans
    (add_le_add (norm_add_le ..) le_rfl)
  rw [norm_smul, Real.norm_of_nonneg hr] at hh
  have hi : l * (ε * (l⁻¹*‖P‖ + ‖V‖ + ‖R‖)) =
      ε * ‖P‖ + l * ε * ‖V‖ + l * ε * ‖R‖ := by field_simp
  have hR := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hl.le he' |>.trans hl')
    (norm_nonneg R)
  have hS := mul_le_mul_of_nonneg_right hl' (norm_nonneg S)
  linarith only [hi,hR,hS,mul_le_mul_of_nonneg_left hh hl.le,
    mul_le_mul_of_nonneg_left hf' hl.le]

end Pointwise

theorem patch_chain_error {l ε : ℝ} (hl : 0 ≤ l) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (z : ℕ → ℝ) (hz : z 0 = 0) (m : ℕ) (w u R : Fin m → ℝ)
    (hw : ∀ i, w i ≤ 1) (hu : ∀ i, 0 ≤ u i) (hR : ∀ i, 0 ≤ R i)
    (step : ∀ i : Fin m, z (i.val + 1) ≤ (1+ε) * z i.val + l * (w i+ε) * u i + R i) :
    z m ≤ l * (∑ i, (w i + inflation m * ε) * u i) + 2^m * ∑ i, R i := by
  induction m with
  | zero => simp [hz]
  | succ m ih =>
    have htail := ih (fun i => w i.castSucc) (fun i => u i.castSucc)
      (fun i => R i.castSucc) (fun i => hw _) (fun i => hu _) (fun i => hR _)
      (fun i => step i.castSucc)
    have hprev :
        (1+ε) * (l * ∑ i : Fin m, (w i.castSucc + inflation m*ε) * u i.castSucc) ≤
        l * ∑ i : Fin m, (w i.castSucc + inflation (m+1)*ε) * u i.castSucc := by
      rw [mul_left_comm, Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hl
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (inflate_step m (hw _) he he') (hu _)
    have herr : (1+ε)*(2^m * ∑ i : Fin m, R i.castSucc) ≤
        2^(m+1) * ∑ i : Fin m, R i.castSucc := by
      rw [← mul_assoc,pow_succ']
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (Finset.sum_nonneg fun _ _ => hR _)
    have hlast : R (Fin.last m) ≤ 2^(m+1) * R (Fin.last m) :=
      le_mul_of_one_le_left (hR _) (one_le_pow₀ (by norm_num))
    have hh : ε ≤ inflation (m+1) * ε := le_mul_of_one_le_left he (inflation_one _)
    have hu' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (w (Fin.last m))) hh) hl) (hu (Fin.last m))
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc R]
    have hs : z (m+1) ≤ (1+ε)*z m + l*(w (Fin.last m)+ε)*u (Fin.last m) + R (Fin.last m) :=
      step (Fin.last m)
    linarith only [hs,hu',hlast,herr,hprev,mul_le_mul_of_nonneg_left htail
      (by positivity : 0 ≤ 1+ε)]

end HaefligerThurston.Factor
