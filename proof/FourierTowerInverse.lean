import FourierTowerWeighted
/-!
# Same-order linear high bounds for signed periodic words

Only the first-order threshold 1/2 is used for inversion. One common
spatial scale converts arbitrary large high derivatives to the weighted
inverse estimate. The resulting coefficient may depend on the order.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Real AffinePlot.Sheets
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {g : Lifts ι} {B H : ℝ} {n : ℕ}

def inversePrice (ι : Type) [Fintype ι] (r : ℕ) :=
  max (inverseCost ι r 1)
    (2+Factor.Coordinates.reverseLimit ι (HaefligerThurston.Tame.cost (r-1)) r)

lemma inversePrice_ge (ι : Type) [Fintype ι] (r : ℕ) : 2 ≤ inversePrice ι r :=
  (le_add_of_nonneg_right ((by norm_num : (0:ℝ)≤2).trans
    (Factor.Coordinates.reverseLimit_ge _ _))).trans (le_max_right _ _)

omit [DecidableEq ι] in
lemma weight (h : torusGauge g 1 ≤ 1/2)
    (hh : 1 ≤ H) (e : torusGauge g (n+1) ≤ H^n) :
    Rescale.Weight (displacement g) (n+1+1) H (HaefligerThurston.Tame.cost n) := by
  have hp := zero_lt_one.trans_le hh
  have h₁ := h.trans (show (1:ℝ)/2≤1 by norm_num)
  have h₂ : torusGauge g (n+1)*H⁻¹^n ≤ 1 := by
    rw [inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul];exact e
  have a := Tame.bound_at (inv_pos.mpr hp) h₁ h₂
  rintro (_|j) hj he x
  · omega
  have y := a.higher j (by omega) x
  rw [norm_iteratedFDeriv_fderiv,inv_pow,inv_mul_eq_div,mul_one,div_le_iff₀ (by positivity)] at y
  exact y

omit [DecidableEq ι] in
lemma inverse_value (g : Lifts ι) (x : Smooth.Space ι) :
    displacement g⁻¹ x = -displacement g (action g⁻¹ x) := by
  have h : action g (action g⁻¹ x) = x := by
    rw [←Function.comp_apply (f:=action g),←action_mul,mul_inv_cancel,action_one,id_eq]
  simp only [displacement,Pi.sub_apply,id_eq,h,neg_sub]

theorem inverse_linear (h : torusGauge g 1 ≤ 1/2) (e : torusGauge g n ≤ B) :
    torusGauge g⁻¹ n ≤ inversePrice ι n * B := by
  have hb := (Tame.gauge_nn g n).trans e
  have hc := inversePrice_ge ι n
  rcases le_total B 1 with small|large
  · exact (inverse_fixed h zero_le_one hb small (e.trans_eq (one_mul _).symm)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hb)
  apply torusGauge_le
  intro x j hj
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero,inverse_value,norm_neg]
    exact ((Tame.size g n _).value.trans e).trans (le_mul_of_one_le_left hb (by linarith))
  | succ j =>
    by_cases hn : n=1
    · subst n
      exact ((Tame.size g⁻¹ 1 x (j+1) hj).trans (reverse_first h)).trans
        (mul_le_mul hc e (Tame.gauge_nn _ _) (by linarith))
    let H := B^((n-1:ℕ):ℝ)⁻¹
    have hh : 1 ≤ H := Real.one_le_rpow large (by positivity)
    have hp : H^(n-1) = B := Real.rpow_inv_natCast_pow hb (by omega)
    have hf := weight (n:=n-1) h hh (by rw [Nat.sub_add_cancel (by omega),hp];exact e)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hf
    let V := HaefligerThurston.Tame.cost (n-1)
    have hv : 0≤V := zero_le_one.trans (HaefligerThurston.Tame.cost_ge _)
    have hx := Rescale.inverse (small_map h) (zero_le_one.trans hh) hv hf
    let K := Factor.Coordinates.reverseLimit ι V n
    have hk : 2 ≤ K := Factor.Coordinates.reverseLimit_ge _ _
    have hd : ‖iteratedFDeriv ℝ (j+1) (action g⁻¹) x‖ ≤ K*B := by
      apply (hx (j+1) (by omega) (by omega) x).trans
      apply mul_le_mul_of_nonneg_left _ ((by norm_num : (0:ℝ)≤2).trans hk)
      exact (pow_le_pow_right₀ hh (by omega : j+1-1 ≤ n-1)).trans_eq hp
    rw [displacement,iteratedFDeriv_sub_apply ((action_smooth g⁻¹).of_le (by simp)).contDiffAt
      contDiffAt_id]
    apply (norm_sub_le _ _).trans
    apply (add_le_add hd (Rapid.id_bound _ (by omega) x)).trans
    have hu : 2+K ≤ inversePrice ι n := le_max_right _ _
    linarith [mul_le_mul_of_nonneg_right hu hb]

end HaefligerThurston.Fourier.Tower
