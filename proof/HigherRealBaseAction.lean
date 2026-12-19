import HigherRealSpatial

/-! Infinitesimal linear action on the anchor variables and its relation
to left and right Weyl multiplication on coefficients. -/

noncomputable section
namespace HaefligerThurston.Pinned
open Module MvPolynomial HigherReal

variable {R J A : Type} [CommRing A] [Fintype J]

def anchor (a b : R) : Derivation A (Coeff R J A) (Coeff R J A) :=
  (∑ c : J, ((X (y c a) : Coeff R J A) • pderiv (y c b) - (X (u c b) : Coeff R J A) • pderiv (u c a))) -
    ∑ c : Option J, (X (m c b) : Coeff R J A) • pderiv (m c a)

omit [Fintype J] in
lemma derive_sum {I V : Type} [Fintype I] [CommRing V] [Algebra A V]
    (f : I → Derivation A V V) (v : V) :
    (∑ j, f j) v = ∑ j, f j v := by
  let ev : Derivation A V V →+ V :=
    { toFun := fun d => d v
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum ev _ _

lemma anchor_formula (a b : R) (v : Coeff R J A) :
    anchor a b v =
    (∑ c : J, (X (y c a) * pderiv (y c b) v - X (u c b) * pderiv (u c a) v)) -
      ∑ c : Option J, X (m c b) * pderiv (m c a) v := by
  simp only [anchor,Derivation.sub_apply,derive_sum,Derivation.smul_apply,smul_eq_mul]

variable [DecidableEq R]

lemma anchor_y (a b r : R) (c : J) :
    anchor a b (X (y c r) : Coeff R J A) = if b=r then X (y c a) else 0 := by
  classical
  rw [anchor_formula]
  by_cases h : b=r <;> simp [y,u,m,pderiv_X,Pi.single_apply,h,Ne.symm,eq_comm,mul_ite]

lemma anchor_u (a b r : R) (c : J) :
    anchor a b (X (u c r) : Coeff R J A) = if a=r then -X (u c b) else 0 := by
  classical
  rw [anchor_formula]
  by_cases h : a=r <;> simp [y,u,m,pderiv_X,Pi.single_apply,h,Ne.symm,eq_comm,mul_ite]

lemma anchor_m (a b r : R) (c : Option J) :
    anchor a b (X (m c r) : Coeff R J A) = if a=r then -X (m c b) else 0 := by
  classical
  rw [anchor_formula]
  by_cases h : a=r <;> simp [y,u,m,pderiv_X,Pi.single_apply,h,Ne.symm,eq_comm,mul_ite]

omit [Fintype J] in
lemma linear_Weyl (a b : R) (c : J) (v : Coeff R J A) :
    Ops.leftY c a (Ops.leftD c b v) =
      (X (y c a) * pderiv (y c b) v - X (u c b) * pderiv (u c a) v) +
      Ops.rightD c b (Ops.rightY c a v) := by
  classical
  simp only [Ops.leftY,Ops.leftD,Ops.rightD,Ops.rightY,LinearMap.sub_apply,
    Op.M_apply,Op.D_apply,pderiv_mul]
  by_cases h : a=b
  · subst b
    rw [pderiv_X_self,pderiv_X_self]
    ring
  · rw [pderiv_X_of_ne (show u c b ≠ u c a by simp [u,Ne.symm h]),
      pderiv_X_of_ne (show y c a ≠ y c b by simp [y,h])]
    ring

variable [Fintype R]

omit [Fintype R] in
lemma marker_trace (a b : R) (v : Coeff R J A) :
    (∑ c : Option J, Ops.marker c b a v) =
    (∑ c : Option J, X (m c b) * pderiv (m c a) v) + (if a=b then v else 0) := by
  simp only [Ops.marker,LinearMap.add_apply,Op.unit,End.mul_apply,
    Op.M_apply,Op.D_apply,Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_option]
  by_cases h : a=b
  · subst b
    simp
  · simp [h,Ne.symm h]

omit [Fintype J] [Fintype R] [DecidableEq R] in
private lemma reorder {V : Type} [AddCommGroup V] (x y z w : V) :
    (x+y)-(z+w) = (x-z)-w+y := by abel

lemma rho_formula (τ : Option J → Aˣ) (a b : R) (e : ℕ) (v : Coeff R J A) :
    Ops.rho τ (linear τ a b e) v =
    anchor a b v - (if a=b then v else 0) +
      ∑ c : J, Ops.rightD c b (Ops.rightY c a v) := by
  rw [rho_linear,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.sum_apply,
    marker_trace,anchor_formula]
  simp only [End.mul_apply,linear_Weyl,Finset.sum_add_distrib]
  exact reorder _ _ _ _

end HaefligerThurston.Pinned
