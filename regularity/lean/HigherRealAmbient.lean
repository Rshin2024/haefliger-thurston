import HigherRealCurrent

/-!
# Weyl laws in the ambient ring of polynomial symbols

The right coordinate action is ordinary multiplication. In
derivative-before-coordinate order the right derivative action is
multiplication by the derivative symbol minus partial differentiation
in the matching coordinate. These formulas apply to arbitrary symbols.
-/

noncomputable section
namespace HaefligerThurston.HigherReal.Ambient
open Matrix Module MvPolynomial HaefligerThurston.Rank

variable {R J S : Type} [CommRing S] [Algebra ℝ S] {i k : ℕ}

def coord (a : R) (b : J) : End ℝ (Full R J S i k) :=
  LinearMap.mulLeft ℝ (X (coordinate b,a))

def coeff : MvPolynomial (R × J) ℝ →+* End ℝ (Full R J S i k) :=
  (Algebra.lmul ℝ (Full R J S i k)).toRingHom.comp
    (aeval (fun j : R × J => (X (coordinate j.2,j.1) : Full R J S i k))).toRingHom

lemma coeff_X (j : R × J) : (coeff (S:=S) (i:=i) (k:=k)) (X j) = coord j.1 j.2 := by
  simp only [coeff,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X]
  rfl

lemma coeff_C (t : ℝ) (f : Full R J S i k) : coeff (C t) f = t • f := by
  simp only [coeff,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C]
  exact (Algebra.smul_def _ _).symm

lemma coeff_stable (Z : Submodule ℝ (Full R J S i k)) (h : ∀ a b, Stable (coord a b) Z)
    (f : MvPolynomial (R × J) ℝ) : Stable (coeff f) Z := by
  induction f using MvPolynomial.induction_on with
  | C t =>
    intro v hv
    rw [coeff_C]
    exact Z.smul_mem _ hv
  | add f g hf hg =>
    intro v hv
    rw [map_add,LinearMap.add_apply]
    exact Z.add_mem (hf hv) (hg hv)
  | mul_X f x hf =>
    intro v hv
    rw [map_mul,coeff_X,End.mul_apply]
    exact hf (h _ _ hv)

def deriv (slot : J → Fin k) (a : R) (b : J) : End ℝ (Full R J S i k) :=
  LinearMap.mulLeft ℝ (X (.inr (.inl (slot b)),a)) -
    ((pderiv (coordinate b,a)).toLinearMap.restrictScalars ℝ)

lemma deriv_apply (slot : J → Fin k) (a : R) (b : J) (v : Full R J S i k) :
    deriv slot a b v = X (.inr (.inl (slot b)),a) * v - pderiv (coordinate b,a) v := rfl

lemma coord_apply (a : R) (b : J) (v : Full R J S i k) :
    coord a b v = X (coordinate b,a) * v := rfl

variable [DecidableEq R]

lemma right [DecidableEq J] (slot : J → Fin k) (a t : R) (b c : J) (v : Full R J S i k) :
    deriv slot t b (coord a c v) =
      coord a c (deriv slot t b v) - if a=t ∧ b=c then v else 0 := by
  rw [deriv_apply,coord_apply,coord_apply,deriv_apply,Derivation.leibniz,pderiv_X,
    smul_eq_mul,smul_eq_mul]
  by_cases h : a=t ∧ b=c
  · obtain ⟨rfl,rfl⟩ := h
    simp;ring
  · have ne : (coordinate c,a) ≠ ((coordinate b,t) : FullLabel J i k × R) := by
      intro e
      exact h ⟨(Prod.mk.inj e).2,by simpa [coordinate,eq_comm] using (Prod.mk.inj e).1⟩
    rw [Pi.single_eq_of_ne ne,ite_eq_right h]
    ring

variable [Fintype R] (z : Fin i → S)

def theta (a b : R) (e : ℕ) : End ℝ (Full R J S i k) :=
  (polynomialCurrent (fullShape J i k).std (fullShape J i k).owner z
    (Current.unit a b) e).restrictScalars ℝ

lemma theta_apply (a b : R) (e : ℕ) (v : Full R J S i k) :
    theta z a b e v = polynomialCurrent (fullShape J i k).std (fullShape J i k).owner z
      (Current.unit a b) e v := rfl

lemma action (a b : R) (e : ℕ) (t : R) (c : J) (v : Full R J S i k) :
    theta z a b e (coord t c v) =
      coord t c (theta z a b e v) + if b=t then coord a c v else 0 := by
  simp only [theta_apply,coord_apply,Current.polynomial_formula,Derivation.leibniz,
    smul_eq_mul,Current.diff_unit]
  have hs : (fullShape J i k).std (coordinate c) = true := rfl
  have ho : (fullShape J i k).owner (coordinate c) = none := rfl
  simp only [hs,ho,Profile.parameter,one_pow,ite_true,Algebra.smul_def,map_one,one_mul]
  by_cases h : b=t <;> simp only [h,ite_true,ite_false] <;> ring

lemma off_diag {a b : R} (h : a ≠ b) (e : ℕ) :
    (theta (J:=J) (k:=k) z a b e : Full R J S i k → Full R J S i k) =
    Current.differential (fullShape J i k).std (fullShape J i k).owner z (Current.unit a b) e :=
  funext fun v => Current.offDiagonal _ _ _ h _ v

lemma same_column {a c b : R} (ha : a ≠ b) (hc : c ≠ b) (e e' : ℕ) :
    Commute (theta (J:=J) (k:=k) z a b e) (theta z c b e') := by
  apply LinearMap.ext
  intro v
  rw [End.mul_apply,End.mul_apply,off_diag z ha,off_diag z hc]
  exact Current.diff_commute _ _ _ ha hc _ _ _

lemma nil {a b : R} (h : a ≠ b) (e : ℕ) :
    LocNil (theta (J:=J) (k:=k) z a b e) := by
  intro v
  rw [off_diag z h]
  exact Current.diff_nil _ _ _ h _ v

end HaefligerThurston.HigherReal.Ambient
