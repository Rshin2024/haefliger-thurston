import PrefixPhaseMode
import PrefixPhaseAmplitude
/-!
# Quantitative torus transport of one input mode

Only the original displacement is charged in the high norm. The power of
A is 7d+n+1. Isotopy to the identity supplies the lattice equivariance and
positive Jacobian packaged in Lift.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase.Lift
open MeasureTheory Smooth Evaluation
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Frame ι} (Y : Lift b)
  {A B : ℝ} {k ξ : Space ι} {r : ℕ}

def inflation (ι : Type) [Fintype ι] (r : ℕ) := (1+(Fintype.card ι:ℝ))*8^(r*r)
def exponent (ι : Type) [Fintype ι] (r : ℕ) := 7*r + Fintype.card ι + 1
def charge (μ : Measure (Space ι)) (b : Frame ι) (r : ℕ) :=
  constant ι r * 2^r * detPrice ι r * inflation ι r ^ exponent ι r * μ.real (tile b)

lemma charge_nn (μ : Measure (Space ι)) (b : Frame ι) (r : ℕ) : 0 ≤ charge μ b r := by
  have h := price_nn ι r
  have e : 0 ≤ μ.real (tile b) := measureReal_nonneg
  unfold charge constant detPrice inflation
  positivity

lemma collect (μ : Measure (Space ι)) (b : Frame ι) (r : ℕ) {A B H : ℝ}
    (h : H^r = 1+B) :
    constant ι r * (inflation ι r*A)^(7*r) * H^r *
        (2^r * (detPrice ι r * (inflation ι r*A)^Fintype.card ι * (inflation ι r*A))) *
        μ.real (tile b) =
      charge μ b r * A^(exponent ι r) * (1+B) := by
  rw [h]
  unfold charge exponent
  simp only [pow_add,mul_pow,pow_one]
  ring

theorem mode (μ : Measure (Space ι)) [μ.IsAddHaarMeasure]
    (hk : Dual b k) (hξ : Dual b ξ) (hξ' : 0 < ‖ξ‖)
    (ha : 1 ≤ A) (hlow : ∀ x, ‖fderiv ℝ Y.h x‖ ≤ A)
    (hinv : ∀ x, ‖fderiv ℝ Y.h.symm x‖ ≤ A)
    (sep : 2*A*‖k‖ ≤ ‖ξ‖) (hr : 0 < r) (hb : 0 ≤ B)
    (hh : Frechet (r+1) B (fun x => Y.h x - x)) (i j : ι) :
    |2*Real.pi*‖ξ‖|^r * ‖coefficient μ b ξ (Y.pushed k i j)‖ ≤
      charge μ b r * A^(exponent ι r) * (1+B) := by
  let H := (1+B)^((r:ℝ)⁻¹)
  have hH : 1 ≤ H := Real.one_le_rpow (le_add_of_nonneg_right hb) (by positivity)
  have he : H^r = 1+B := Real.rpow_inv_natCast_pow (by positivity) hr.ne'
  let D := inflation ι r*A
  have hv : A ≤ 8^(r*r)*A := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hD : 8^(r*r)*A ≤ D := by
    unfold D inflation
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  have hd := ha.trans (hv.trans hD)
  have u := Y.J_all ha hH hlow he hh
  have v (x : Space ι) (i j : ι) : At H r 0 D (Y.J i j) x :=
    (u i j x).enlarge (by positivity) hD
  have w (x : Space ι) : At H r 0 (2^r * (detPrice ι r * D^Fintype.card ι * D))
      (Y.jacobian * Y.J i j) x :=
    (Y.J_det hH (by positivity) (v x)).mul (v x i j) hH
  have h₁ : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hξ'),inv_mul_cancel₀ hξ'.ne']
  have h₂ : ‖‖ξ‖⁻¹ • k‖ * A ≤ 1/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hξ'),mul_assoc,
      inv_mul_le_iff₀ hξ']
    linarith
  have h₃ : ‖‖ξ‖⁻¹ • k‖ ≤ 1 :=
    (le_mul_of_one_le_right (norm_nonneg _) ha).trans (h₂.trans (by norm_num))
  have hg (l : ι) (x : Space ι) : At H r 0 D
      (Y.grad (‖ξ‖⁻¹ • k) (‖ξ‖⁻¹ • ξ) l) x := by
    unfold D inflation
    rw [mul_assoc]
    exact Y.grad_bound hH (ha.trans hv) (fun i j => u i j x) h₃ h₁ l
  have hs (x : Space ι) : (4*D^2)⁻¹ ≤ value x
      (square (Y.grad (‖ξ‖⁻¹ • k) (‖ξ‖⁻¹ • ξ))) := by
    apply le_trans _ (Y.lower ha h₁ h₂ hinv x)
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hv.trans hD) _) (by norm_num))
  rw [pushed_coefficient Y μ hk hξ]
  have e := nonstationary μ (Y.oscillation_wave hk hξ hξ') (Y.grad_per _ _)
    (Y.jacobian_per.mul (Y.J_per i j)) hH hd hg hs w
  exact e.trans_eq (collect μ b r he)

end HaefligerThurston.Prefix.Phase.Lift
