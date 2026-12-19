import RapidGauge

/-! Inversion preserves rapidity. At order n+1, the chain rule uses
the inverse through order n in all but one factor. The last factor
is absorbed using smallness through order n+1 of the forward map. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Assembly Filter Metric
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {g : Diff E} {n : ℕ}

lemma inverse_move (g : Diff E) :
    move g⁻¹ = -(move g ∘ act g⁻¹) := by
  funext p
  simp only [move,act,Pi.sub_apply,Function.comp_apply,id_eq,Pi.neg_apply,smul_inv_smul,neg_sub]

lemma inverse_d (g : Diff E) : fderiv ℝ (move g⁻¹) = -
    (fun y => ContinuousLinearMap.compL ℝ E E E ((fderiv ℝ (move g) ∘ act g⁻¹) y)
      (fderiv ℝ (act g⁻¹) y)) := by
  funext x
  rw [inverse_move,fderiv_neg,fderiv_comp _ ((smooth_move g).differentiable (by simp) _)
    ((smooth g⁻¹).differentiable (by simp) _)]
  rfl

variable [ProperSpace E]

lemma inverse_zero (g : Diff E) (n : ℕ) : gauge g⁻¹ 0 ≤ gauge g n := by
  apply gauge_le
  intro x i hi
  rw [show i = 0 by omega,norm_iteratedFDeriv_zero,inverse_move,Pi.neg_apply,norm_neg]
  exact (gauge_size g n _).value

def coefficient (n : ℕ) :=
  (∑ i ∈ Finset.range (n+1), (n.choose i:ℝ))*((n.factorial:ℝ)*2^n)

lemma inverse_estimate (g : Diff E) (n : ℕ) (h : gauge g⁻¹ n ≤ 1) :
    gauge g⁻¹ (n+1) ≤ gauge g (n+1) +
        coefficient n * gauge g (n+1) * (gauge g⁻¹ (n+1) + 1) := by
  have hk : 0 ≤ coefficient n := by unfold coefficient; positivity
  have a := gauge_nn g (n+1)
  have b := gauge_nn g⁻¹ (n+1)
  apply gauge_le
  intro x i hi
  cases i with
  | zero =>
    exact ((gauge_size g⁻¹ 0 x 0 le_rfl).trans (inverse_zero g _)).trans
      (le_add_of_nonneg_right (by positivity))
  | succ i =>
    have hil : i ≤ n := Nat.le_of_succ_le_succ hi
    have hd := (smooth_move g).fderiv_right (m:=∞) (by simp)
    have hu := (smooth g⁻¹).fderiv_right (m:=∞) (by simp)
    have hh := hd.comp (smooth g⁻¹)
    have q := At.compose hd (gauge_size g (n+1) _).next ((gauge_size g⁻¹ n x).mono le_rfl h)
    have u := (gauge_size g⁻¹ (n+1)).action x
    have e := bilinear hh hu (q.mono hil le_rfl) (u.mono hil le_rfl)
    rw [←norm_iteratedFDeriv_fderiv,inverse_d,iteratedFDeriv_neg,Pi.neg_apply,norm_neg]
    apply e.trans
    apply le_add_of_nonneg_of_le a
    have hs : (∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)) ≤
        (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)) := by
      simp only [← Nat.cast_sum,Nat.sum_range_choose]
      exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hil)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (mul_le_mul_of_nonneg_right hs q.nonneg).trans
    unfold coefficient
    rw [show (1:ℝ)+1 = 2 by norm_num]
    exact le_of_eq (by ring)

end HaefligerThurston.Rapid
