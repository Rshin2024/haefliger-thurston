import HigherRealMarkers

/-!
# The positive current selecting all coefficient parameters

For f(t) = 1 − ∏(1 − t/τ_c), the fields f(t)^(e+1) x_a ∂_b
belong to the pinned algebra. They act at every coefficient cell as
the ordinary linear vector field, without a denominator in t.
-/

noncomputable section
namespace HaefligerThurston.Pinned
open Module MvPolynomial
variable {R J A : Type} [CommRing A] [Fintype J] (τ : Option J → Aˣ)

def selector : Scalar R A :=
  1 - ∏ c, (1 - X none * C (↑(τ c)⁻¹ : A))

def parameters {i : ℕ} (j : Fin i) : Params A i :=
  1 - ∏ c, (1 - X j * C (↑(τ c)⁻¹ : A))

lemma selector_zero : atTime 0 (selector (R:=R) τ) = 0 := by
  simp [selector,atTime]

lemma selector_at (c : Option J) :
    atTime (τ c : A) (selector τ) = (1 : MvPolynomial R A) := by
  simp only [selector,atTime,map_sub,map_prod,map_one,map_mul,aeval_X,aeval_C,
    MvPolynomial.algebraMap_eq]
  rw [Finset.prod_eq_zero (Finset.mem_univ c),sub_zero]
  rw [←map_mul,Units.mul_inv,map_one,sub_self]

lemma selector_origin : atOrigin (τ none : A) (selector (R:=R) τ) = 1 := by
  simp only [selector,atOrigin,map_sub,map_prod,map_one,map_mul,aeval_X,aeval_C,
    Algebra.algebraMap_self_apply]
  rw [Finset.prod_eq_zero (Finset.mem_univ none),sub_zero]
  rw [Units.mul_inv,sub_self]

lemma selector_partial (a : R) : pderiv (some a) (selector τ) = 0 := by
  classical
  rw [selector,map_sub,pderiv_one,HigherReal.deriv_prod]
  simp

lemma L_selector (c : Option J) :
    Ops.L τ c (selector τ) = (1 : Ops R J A) := by
  cases c with
  | none => rw [Ops.L,AlgHom.comp_apply,selector_origin,map_one]
  | some c => rw [Ops.L,AlgHom.comp_apply,selector_at,map_one]

variable [DecidableEq R]

def linear (a b : R) (e : ℕ) : K R (τ none : A) :=
  ⟨fun j => if b=j then selector τ ^ (e+1) * X (some a) else 0, by
    intro j
    dsimp only
    split
    · simp only [map_mul,map_pow,selector_zero,zero_pow (Nat.succ_ne_zero e),zero_mul,
        selector_origin,one_pow,one_mul]
      simp [atOrigin]
    · simp⟩

lemma linear_apply (a b : R) (e : ℕ) (j : R) :
    (linear τ a b e).val j = if b=j then selector τ ^ (e+1) * X (some a) else 0 := rfl

lemma linear_partial (a b : R) (e : ℕ) (j d : R) :
    pderiv (some d) ((linear τ a b e).val j) =
      if b=j ∧ a=d then selector τ ^ (e+1) else 0 := by
  by_cases h : b=j
  · by_cases k : a=d
    · subst d
      simp [linear_apply,h,selector_partial]
    · simp [linear_apply,h,selector_partial,pderiv_X_of_ne (by
        exact fun e' : some a = some d => k (Option.some.inj e')),k]
  · simp [linear_apply,h]

variable [Fintype R]

lemma linear_bracket (a b : R) (e : ℕ) (g : K R (τ none : A)) (d : R) :
    (⁅linear τ a b e,g⁆ : K R (τ none : A)).val d =
    selector τ ^ (e+1) * (X (some a) * pderiv (some b) (g.val d) -
      if b=d then g.val a else 0) := by
  rw [K.bracket,br,transport,transport]
  simp only [linear_partial]
  by_cases h : b=d <;>
    simp [linear_apply,h,ite_mul,mul_ite,Finset.sum_ite_eq] <;> ring

lemma cell_T_linear (a b : R) (e : ℕ) (c : Option J) :
    (Ops.cell τ c).T (linear τ a b e).val = Ops.Y c a * Ops.U c b := by
  change (∑ j, Ops.L τ c ((linear τ a b e).val j) * Ops.U c j) = _
  rw [Finset.sum_eq_single b]
  · rw [linear_apply,ite_eq_left rfl,map_mul,map_pow,L_selector,one_pow,one_mul,Ops.L_x]
  · intro j _ hj
    rw [linear_apply,ite_eq_right hj.symm,map_zero,zero_mul]
  · simp

lemma cell_J_linear (a b : R) (e : ℕ) (c : Option J) :
    (Ops.cell τ c).J (jac (linear τ a b e).val) = Ops.marker c b a := by
  change (∑ j, ∑ d, Ops.L τ c (pderiv (some d) ((linear τ a b e).val j)) * Ops.marker c j d) = _
  simp only [linear_partial]
  rw [Finset.sum_eq_single b]
  · simp [apply_ite (Ops.L τ c),L_selector,ite_mul,Finset.sum_ite_eq]
  · intro j _ hj
    simp [hj.symm]
  · simp

lemma rho_linear (a b : R) (e : ℕ) :
    Ops.rho τ (linear τ a b e) =
      (∑ c : J, Ops.leftY c a * Ops.leftD c b) - ∑ c : Option J, Ops.marker c b a := by
  simp only [Ops.rho,LinearMap.sum_apply,Cell.rho_apply,cell_T_linear,cell_J_linear,
    Finset.sum_sub_distrib]
  rw [Fintype.sum_option]
  simp [Ops.Y,Ops.U]

end HaefligerThurston.Pinned
