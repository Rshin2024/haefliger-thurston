import PrefixBilinearDiff
/-!
# Sharp Bernstein bounds for an actual finite cutoff

In particular the derivative estimate gains exactly one factor T per
derivative, without a dimension-dependent factor in its exponent.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase.Blend
open MeasureTheory Smooth Evaluation Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T M : ℝ} {f : Space ι → ℂ}

lemma filter_sum (T : ℝ) (u : (ι → ℤ) → ℂ) :
    (∑ m ∈ box ι (2*T), (count T m:ℂ) * u m) =
      ∑ k ∈ outer ι T, ∑ j ∈ inner ι T, u (k-j) := by
  have e (m) : (count T m:ℂ) * u m =
      ∑ j ∈ inner ι T, if m+j ∈ outer ι T then u m else 0 := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rfl
  simp_rw [e]
  rw [sum_comm,sum_comm (s:=outer ι T)]
  apply sum_congr rfl;intro j hj
  rw [←sum_filter]
  apply sum_bij (fun m _ => m+j)
  · exact fun m hm => (mem_filter.mp hm).2
  · exact fun _ _ _ _ h => add_right_cancel h
  · intro k hk
    exact ⟨k-j,mem_filter.mpr ⟨mem_box (sub_outer hj hk),by simpa using hk⟩,sub_add_cancel _ _⟩
  · intro m _
    rw [add_sub_cancel_right]

lemma factor (ht : 0 ≤ T) (f : Space ι → ℂ) :
    (cutoff ι ht).truncate f =
      ((inner ι T).card:ℂ)⁻¹ • matrix (outer ι T) (inner ι T) f (fun _ => 1) (fun _ => 1) := by
  funext x
  let u := fun m => coeff f m * char (freq m) x
  have e (m : ι → ℤ) : ((cutoff ι ht).χ m * coeff f m) * char (freq m) x =
      ((inner ι T).card:ℂ)⁻¹ * ((count T m:ℂ) * u m) := by
    change ((↑(fraction T m):ℂ) * _) * _ = _
    rw [fraction,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,div_eq_mul_inv]
    unfold u
    ring
  simp only [Cutoff.truncate,e,←Finset.mul_sum,filter_sum,Pi.smul_apply,smul_eq_mul,matrix,one_mul,u]

lemma differential_outer (ht : 1 ≤ T) (k : ι → ℤ) (hk : k ∈ outer ι T) :
    ‖differential (freq k)‖ ≤ 4*Real.pi*T := by
  apply (differential_norm _).trans
  apply (mul_le_mul_of_nonneg_left (band_iff.mp hk) (by positivity : 0 ≤ 2*Real.pi)).trans
  nlinarith [mul_nonneg Real.pi_pos.le (zero_le_one.trans ht)]

def cost (ι : Type) [Fintype ι] (r : ℕ) :=
  (8*Real.pi)^r * ((base ι)^Fintype.card ι + 1) * volume.real (cell ι)

lemma cost_nonneg (ι : Type) [Fintype ι] (r : ℕ) : 0 ≤ cost ι r := by
  have hv : 0 ≤ volume.real (cell ι) := measureReal_nonneg
  unfold cost base;positivity

theorem sharp (ht : 1 ≤ T) (hf : Continuous f) (hM : ∀ x, ‖f x‖ ≤ M)
    (x : Space ι) (r : ℕ) :
    ‖iteratedFDeriv ℝ r ((cutoff ι (zero_le_one.trans ht)).truncate f) x‖ ≤
      cost ι r * T^r * M := by
  have hT := zero_le_one.trans ht
  have hm := (norm_nonneg _).trans (hM 0)
  have hb := inner_pos ι hT
  have hv : 0 ≤ volume.real (cell ι) := measureReal_nonneg
  have hc : ((outer ι T).card:ℝ) + (inner ι T).card ≤
      ((base ι)^Fintype.card ι+1)*(inner ι T).card := by
    rw [add_mul,one_mul]
    exact add_le_add_left (ratio ι ht) _
  let one := fun _ : ι → ℤ => (1:ℂ)
  have ha (k) : ‖one k‖ ≤ 1 := by simp [one]
  have hs := matrix_estimate hf hm hM (s:=outer ι T) (t:=inner ι T)
    (fun k _ => ha k) (fun k _ => ha k) (by positivity : 0 < 4*Real.pi*T)
    (differential_outer ht) (fun j hj => differential_outer ht j (inside_outer hj)) x r
  rw [factor,iteratedFDeriv_const_smul_apply ((matrix_smooth ..).of_le (by simp)).contDiffAt,
    norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hb]
  apply hs.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hm)
    hv) (by positivity : 0 ≤ (2*(4*Real.pi*T))^r)).trans
  rw [show 2*(4*Real.pi*T) = (8*Real.pi)*T by ring,mul_pow,cost]
  exact le_of_eq (by ring)

lemma exact_low (ht : 0 ≤ T) (h : Trig T f) :
    (cutoff ι ht).truncate f = f := by
  have e : band ι T ⊆ box ι (2*T) := fun k hk => mem_box ((band_iff.mp hk).trans (by linarith))
  funext x
  rw [Cutoff.truncate,h.expansion]
  apply Eq.trans (Finset.sum_subset e (fun k _ hk => ?_)).symm
  · exact sum_congr rfl fun k hk => by rw [(cutoff ι ht).core k (band_iff.mp hk),one_mul]
  · rw [h.vanishes k (lt_of_not_ge (mt band_iff.mpr hk)),mul_zero,zero_mul]

theorem bernstein (ht : 1 ≤ T) (hf : Trig T f) (hM : ∀ x, ‖f x‖ ≤ M)
    (x : Space ι) (r : ℕ) :
    ‖iteratedFDeriv ℝ r f x‖ ≤ cost ι r * T^r * M := by
  have e := sharp ht hf.continuous hM x r
  rwa [exact_low _ hf] at e

end HaefligerThurston.Prefix.Phase.Blend
