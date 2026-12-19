import PrefixFourierPush
/-!
# The nonstationary torus transport bound

The field is a finite-band periodic lift with complex components. The
high input is just the C^(d+1) displacement of the old transformation,
appearing linearly. No higher norm of the inverse is needed. The
output estimate holds in the actual Fréchet norm at every order ≤ s.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase
open MeasureTheory Smooth Evaluation

lemma sum_bound {I : Type} {c M : ℝ} (hc : 0 ≤ c)
    (S : Finset I) (v : I → ℂ) (h : ∀ i ∈ S, c * ‖v i‖ ≤ M) :
    c * ‖∑ i ∈ S, v i‖ ≤ S.card * M := by
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc).trans
  rw [Finset.mul_sum,← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ h

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L T A B M : ℝ} {v : Spectrum ι}
  {s d : ℕ}

namespace Lift
variable (Y : Lift (standard ι))

def price (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) :=
  Fintype.card ι * 3^Fintype.card ι * volume.real (tile (standard ι)) *
    charge volume (standard ι) d

lemma price_nn (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) : 0 ≤ price ι d := by
  have a := charge_nn volume (standard ι) d
  have b : 0 ≤ volume.real (tile (standard ι)) := measureReal_nonneg
  unfold price;positivity

theorem coefficient_bound (hl : 1 ≤ L) (ha : 1 ≤ A) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (h₁ : ∀ x, ‖fderiv ℝ Y.h x‖ ≤ A)
    (h₂ : ∀ x, ‖fderiv ℝ Y.h.symm x‖ ≤ A)
    (hd : 0 < d) (hh : Frechet (d+1) B (fun x => Y.h x - x))
    (hv : ∀ i, Trig L (v i)) (hM : ∀ i x, ‖v i x‖ ≤ M)
    (i : ι) (m : ι → ℤ) (hsep : 2*A*L < ‖freq m‖) :
    |2*Real.pi*‖freq m‖|^d * ‖coeff (Y.push v i) m‖ ≤
      price ι d * A^(exponent ι d) * L^Fintype.card ι * (1+B) * M := by
  have hp := (show 0 < 2*A*L by positivity).trans hsep
  let U := charge volume (standard ι) d * A^(exponent ι d) * (1+B)
  let C := M * volume.real (tile (standard ι)) * U
  have hh' := charge_nn volume (standard ι) d
  have hu : 0 ≤ U := by unfold U;positivity
  have hh'' : 0 ≤ volume.real (tile (standard ι)) := measureReal_nonneg
  have hc : 0 ≤ C := by unfold C;positivity
  have h (j : ι) (k : ι → ℤ) (hk : k ∈ band ι L) :
      |2*Real.pi*‖freq m‖|^d * ‖coeff (v j) k * coeff (Y.pushed (freq k) i j) m‖ ≤ C := by
    have e := Y.mode volume (freq_dual k) (freq_dual m) hp ha h₁ h₂
      ((mul_le_mul_of_nonneg_left (band_iff.mp hk) (by positivity)).trans hsep.le)
      hd hb hh i j
    rw [norm_mul,mul_left_comm]
    exact mul_le_mul (coeff_bound (hM j) k) e (by positivity) (by positivity)
  rw [Y.push_formula hv i m]
  have q := sum_bound (by positivity : 0 ≤ |2*Real.pi*‖freq m‖|^d) Finset.univ
    (fun j => ∑ k ∈ band ι L, coeff (v j) k * coeff (Y.pushed (freq k) i j) m)
    (fun j _ => sum_bound (by positivity) (band ι L)
      (fun k => coeff (v j) k * coeff (Y.pushed (freq k) i j) m) (h j))
  apply q.trans
  rw [Finset.card_univ]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (band_size ι hl) hc)
    (by positivity : 0 ≤ (Fintype.card ι:ℝ))).trans
  unfold C U price
  rw [mul_pow]
  exact le_of_eq (by ring)

/-- Same slope in the output frequency as in the transport lemma. -/
theorem transport (hl : 1 ≤ L) (ha : 1 ≤ A) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (h₁ : ∀ x, ‖fderiv ℝ Y.h x‖ ≤ A)
    (h₂ : ∀ x, ‖fderiv ℝ Y.h.symm x‖ ≤ A)
    (hd : s+Fintype.card ι < d) (hh : Frechet (d+1) B (fun x => Y.h x - x))
    (hv : ∀ i, Trig L (v i)) (hM : ∀ i x, ‖v i x‖ ≤ M)
    (P : Cutoff ι T) (hsep : 2*A*L ≤ T)
    (i : ι) (x : Space ι) (r : ℕ) (hr : r ≤ s) :
    ‖iteratedFDeriv ℝ r (Y.push v i - P.truncate (Y.push v i)) x‖ ≤
      (price ι d * 2 * 6^Fintype.card ι) * A^(7*d+Fintype.card ι+1) *
        L^Fintype.card ι * T⁻¹^(d-s-Fintype.card ι) * (1+B) * M := by
  have hT : 1 ≤ T := (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) ha) hl).trans hsep
  have hc := price_nn ι d
  apply (P.estimate (Y.push_cont hv i) (Y.push_per hv i) hT hd
    (by positivity : 0 ≤ price ι d * A^(exponent ι d) * L^Fintype.card ι * (1+B) * M)
    (fun m hs => Y.coefficient_bound hl ha hb hm h₁ h₂ (by omega) hh hv hM i m
      (hsep.trans_lt hs)) x r hr).trans
  unfold exponent
  exact le_of_eq (by ring)

end Lift
end HaefligerThurston.Prefix.Phase
