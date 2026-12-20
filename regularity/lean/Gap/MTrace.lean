import Gap.MMean
import Gap.MWord
import Gap.GMoment

/-!
# The matrix-word trace equals the Haar moment of the operator power

The scalar Haar formulas are read only almost everywhere. All averaging
is over finite index sets and the outer Haar moments are integrable.
-/
noncomputable section
namespace Gap
open MeasureTheory Filter
open scoped InnerProductSpace

theorem haar_inner {A : Mat ℝ} (ha : A.det = 1) (N u : ℝ) :
    ⟪V A (haarℓ N u),haarℓ N u⟫_ℝ =
      ∫ x, |A.den x|⁻¹ * haar N u (A.mob x) * haar N u x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [V_apply_rep_ae ha (haarℓ N u) (haar N u) (haarℓ_ae N u),
    haarℓ_ae N u] with x hx he
  rw [Real.inner_apply,hx,he,mul_comm]

theorem trc_haar {A : Mat ℝ} (ha : A.det = 1) (N : ℝ) :
    trc N A = N * ∫ u, cut u * ⟪V A (haarℓ N u),haarℓ N u⟫_ℝ := by
  simp only [trc,haar_inner ha]

variable {I : Type} [Fintype I]

theorem moment_avg (N : ℝ) (A : I → Op) :
    avg (fun i => N * ∫ u, cut u * ⟪A i (haarℓ N u),haarℓ N u⟫_ℝ) =
      N * ∫ u, cut u * ⟪meanOp A (haarℓ N u),haarℓ N u⟫_ℝ := by
  simp only [inner_meanOp_left,avg,← Finset.mul_sum,← mul_div_assoc]
  simp_rw [integral_div, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (fun i _ => C_moment_integrable_all N (A i))]
  rw [← Finset.mul_sum,mul_div_assoc]

variable {p : ℕ} {M : I → Mat ℤ} {δ : ℝ}

theorem powerTrace_eq_all (h : Letters p M δ) (j : ℕ) (N : ℝ) :
    powerTrace p j M N =
      N * ∫ u, cut u * ⟪((P p M)^j) (haarℓ N u),haarℓ N u⟫_ℝ := by
  rw [power_expansion h j, ← moment_avg]
  apply congrArg avg
  funext l
  exact trc_haar (word_det_one h j l) N

theorem powerTrace_eq (h : Letters p M δ) (j : ℕ) {N : ℝ} (_hN : 0 < N) :
    powerTrace p j M N =
      N * ∫ u, cut u * ⟪((P p M)^j) (haarℓ N u),haarℓ N u⟫_ℝ :=
  powerTrace_eq_all h j N

#print axioms P_symm
#print axioms Q_square
#print axioms P_contraction
#print axioms P_apply_rep_ae
#print axioms powerTrace_eq

end Gap
