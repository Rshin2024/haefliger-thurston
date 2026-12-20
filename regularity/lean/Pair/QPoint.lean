import Pair.QCost

/-! Pointwise estimate for a covector outside a ball of radius δ. -/
noncomputable section
namespace HTPair
open MeasureTheory Set
open scoped ENNReal
variable {d : Shape} {G : Type} [Group G] {F : Fin d.p → G} {flatG : G → Prop}

namespace Coeffs
variable {P : Dynamics d G} (D : Coeffs P F flatG)

variable [Countable G]
open scoped Classical

def price (d : Shape) (δ : ℝ) := (1 + (δ^d.d)⁻¹)^2

lemma pay_scalar {δ J : ℝ} (hδ : 0 < δ) (hj : 0 < J) {ξ : E d} (h : δ ≤ ‖ξ‖)
    (v : ℝ) :
    (density d ξ / Real.sqrt J * v)^2 ≤
      price d δ * (J⁻¹ * (‖ξ‖^d.d * v)^2) := by
  have hm : δ^d.d ≤ ‖ξ‖^d.d := pow_le_pow_left₀ hδ.le h _
  have h₀ : 0 < δ^d.d := pow_pos hδ _
  have he : density d ξ ≤ (1 + (δ^d.d)⁻¹)*‖ξ‖^d.d := by
    rw [density, add_mul,one_mul]
    have h' := mul_le_mul_of_nonneg_left hm (inv_pos.mpr h₀).le
    rw [inv_mul_cancel₀ h₀.ne'] at h'
    linarith
  rw [mul_pow, div_pow,Real.sq_sqrt hj.le,div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (density_pos d ξ).le he 2)
      (inv_nonneg.mpr hj.le)) (sq_nonneg _)).trans_eq ?_
  unfold price
  ring

lemma pay_bound (j : G × Fin d.p) (a : G) (δ : ℝ) (hδ : 0 < δ) (x : P.X) :
    (if P.space.first x a ∧ δ ≤ ‖x.2‖ then ENNReal.ofReal ((D.Kraw j x a)^2) else 0) ≤
      ENNReal.ofReal (price d δ) * (ENNReal.ofReal ((P.J a x.1)⁻¹) *
        P.extend (D.energyAt j a) (x.1, P.cov a x.1 x.2)) := by
  split
  next hx =>
    by_cases hh : P.cov a x.1 x.2 ∈ window d
    · let q : Freq d := ⟨_,hh⟩
      have hq : P.space.first (P.point (x.1,q)) a := hx.1
      rw [Kraw,dite_eq_left hh,Dynamics.extend]
      simp only [dite_eq_left hh]
      change _ ≤ ENNReal.ofReal (price d δ) * (ENNReal.ofReal ((P.J a x.1)⁻¹) *
        D.energyAt j a (x.1,q))
      rw [energyAt,ite_eq_left hq,← ENNReal.ofReal_mul (inv_nonneg.mpr (P.J_pos a x.1).le),
        ← ENNReal.ofReal_mul (show 0 ≤ price d δ from sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [q]
      rw [P.trans_cov]
      exact pay_scalar hδ (P.J_pos a x.1) hx.2 _
    · simp [Kraw,hh]
  next => exact zero_le

end Coeffs
end HTPair
