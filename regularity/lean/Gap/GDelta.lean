import Gap.GUpper
import Gap.GIdentity
import Gap.GMoment
import Gap.GSupport
import Mathlib.MeasureTheory.Group.Integral

/-!
# Haar energy as the difference of two interval energies

Translation invariance identifies the two half-interval contributions.
For the comparison with the weighted form, the cutoff only acts on u.
-/
noncomputable section
namespace Gap
open MeasureTheory
open scoped InnerProductSpace

private theorem shift_energy {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (a : ℝ) :
    Integrable (fun u => (f u + f (u+a))/2 - g u) ∧
      (∫ u, (f u + f (u+a))/2 - g u) = (∫ u, f u) - ∫ u, g u := by
  have ha : Integrable (fun u => f (u+a)) :=
    (measurePreserving_add_right volume a).integrable_comp_of_integrable hf
  have hh : Integrable (fun u => (f u + f (u+a))/2) := (hf.add ha).div_const (2:ℝ)
  refine ⟨hh.sub hg,?_⟩
  rw [integral_sub hh hg,integral_div,integral_add hf ha,
    integral_add_right_eq_self f a]
  ring

/-- The uncut Haar product is integrable by the moving average estimate. -/
theorem haar_difference {N : ℝ} (hN : 0 < N) (x y : H) :
    Integrable (fun u => N * (⟪x,haarℓ N u⟫_ℝ * ⟪y,haarℓ N u⟫_ℝ)) ∧
    (∫ u, N * (⟪x,haarℓ N u⟫_ℝ * ⟪y,haarℓ N u⟫_ℝ)) = B (2*N) x y - B N x y := by
  simp_rw [mean_haar hN x y]
  exact shift_energy (mean_integrable (2*N) x y) (mean_integrable N x y) (1/(2*N))

theorem C_le {N : ℝ} (hN : 0 < N) (x : H) :
    C N x x ≤ B (2*N) x x - B N x x := by
  obtain ⟨hi,he⟩ := haar_difference hN x x
  rw [C,←he,← integral_const_mul]
  apply integral_mono ((C_integrable hN x x).const_mul N) hi
  intro u
  apply mul_le_mul_of_nonneg_left _ hN.le
  rw [mul_assoc]
  have cut_le : cut u ≤ 1 := max_le zero_le_one (min_le_left _ _)
  exact mul_le_of_le_one_left (mul_self_nonneg _) cut_le

theorem C_eq {N : ℝ} (hN : 1 ≤ N) (x y : H)
    (hx : ∀ᵐ t : ℝ, 3 < |t| → x t = 0) :
    C N x y = B (2*N) x y - B N x y := by
  rw [C,← (haar_difference (zero_lt_one.trans_le hN) x y).2,← integral_const_mul]
  simp_rw [cut_haarℓ hN x hx]

end Gap
