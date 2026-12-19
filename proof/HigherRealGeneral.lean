import HigherRealChain

/-!
# General real coefficient algebras

Scalar extension from a rational domain to the reals need not be a
domain. Componentwise linear functionals on the coefficients give the
same polynomial detection result without an integral-domain hypothesis.
-/

noncomputable section
namespace HaefligerThurston.HigherReal
open Module Matrix MvPolynomial HaefligerThurston.Rank

variable {A D L U S : Type} [Fintype A] [DecidableEq A] [Fintype D]
    [CommRing S] [Algebra ℝ S]

lemma expand_zero (p : Profile A L U) (v : (A → D) → S) :
    expand p.col v = 0 ↔ p.vanishes v := by
  classical
  constructor
  · intro h y
    have he : eval (fun j => algebraMap ℝ S (y j.1 j.2)) (expand p.col v) =
        ∑ i, p.probe y i • v i := by
      rw [expand_formula,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [word,Profile.probe,map_mul,map_prod,eval_C,eval_X,Algebra.smul_def]
      rw [mul_comm]
    rw [←he,h,map_zero]
  · intro h
    apply MvPolynomial.ext
    intro a
    rw [coeff_zero]
    apply zero_of_tests
    intro ℓ
    have hz : expand p.col (ℓ ∘ v) = 0 := by
      apply (expand_vanishes p _).mpr
      intro y
      have hy := congrArg ℓ (h y)
      simpa only [map_sum,map_smul,smul_eq_mul,map_zero,Function.comp_apply] using hy
    have he := congrArg (coeff a) hz
    rw [coeff_zero] at he
    refine Eq.trans ?_ he
    rw [expand_power,expand_power,coeff_sum,coeff_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_monomial,coeff_monomial]
    split <;> simp

namespace Ambient.Conditions
variable {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    {i k r : ℕ} {slot : J → Fin k} {z : Fin i → S}
    {Z B : Submodule ℝ (Full R J S i k)} (H : Conditions slot z Z B)

/-- Direct construction of the homogeneous lifts without assuming the
inert scalar ring is a domain. -/
def polynomials (q : Pivot R J r) : H.weyl.Polynomials q i where
  S := Full R J S i k
  parameter := C ∘ z
  K := Weyl.Labels q i k → ℕ
  degree := degree
  duals _ := k
  col := columns
  coeff a := ((lift a).restrictScalars ℝ).comp (projectLinear q)
  finite v _ := by
    obtain ⟨s,hs⟩ := slice_finite (project q v)
    refine ⟨s,fun a ha => ?_⟩
    exact (expand_zero (profile (columns a)) _).mp (hs a ha)
  detect v h := by
    have right (t : R) (b : J) (f : Full R J S i k) :
        f * X (coordinate b,t) = H.weyl.φ (H.weyl.y t b) f := by
      change _ = coeff (X (t,b)) f
      rw [coeff_X,coord_apply,mul_comm]
    exact detect q H.weyl LinearMap.id LinearMap.id (fun _ => rfl) right v
      (slice_detect (project q v) fun a => (expand_zero (profile (columns a)) _).mpr (h a))
  action a X e v := by
    apply (expand_zero (profile (columns a)) _).mp
    rw [map_sub,sub_eq_zero,expand_current]
    change slice a (project q (H.weyl.combined q X e v)) =
      polynomialCurrent (Weyl.shape q i k).std (Weyl.shape q i k).owner (C ∘ z)
        X e (slice a (project q v))
    have hact : H.weyl.allRows (extendMatrix q X) e v =
        polynomialCurrent (fullShape J i k).std (fullShape J i k).owner z
          (extendMatrix q X) e v := by
      simp only [Weyl.allRows,LinearMap.sum_apply,LinearMap.smul_apply,weyl,theta_apply]
      exact Current.all_units _ _ _ _ _ _
    rw [←Weyl.allRows_extend,hact,project_current,slice_current]

theorem exact_general (H : Conditions slot z Z B) (h : Fintype.card J + i < Fintype.card R) :
    Z ≤ B :=
  H.weyl.exact_of_polynomials h (fun _ q => ⟨H.polynomials q⟩)

end Ambient.Conditions
end HaefligerThurston.HigherReal
