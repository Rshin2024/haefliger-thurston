import HigherRealGeneral

/-! The ambient current equations at matrix units use only integer
constants. This version works over a general coefficient ring and
commutes with changes of that ring. -/

noncomputable section
namespace HaefligerThurston.HigherReal.Basic
open Matrix Module MvPolynomial

variable {R J S T : Type} [CommRing S] [CommRing T] {i k : ℕ}
    (slot : J → Fin k) (z : Fin i → S)

def coord (a : R) (c : J) : End S (Full R J S i k) :=
  LinearMap.mulLeft S (X (coordinate c,a))

def deriv (a : R) (c : J) : End S (Full R J S i k) :=
  LinearMap.mulLeft S (X (.inr (.inl (slot c)),a)) - (pderiv (coordinate c,a)).toLinearMap

lemma map_coord (f : S →+* T) (a : R) (c : J) (v : Full R J S i k) :
    map f (coord a c v) = coord a c (map f v) := by
  simp only [coord,LinearMap.mulLeft_apply,map_mul,map_X]

lemma map_deriv (f : S →+* T) (a : R) (c : J) (v : Full R J S i k) :
    map f (deriv slot a c v) = deriv slot a c (map f v) := by
  rw [deriv,deriv,LinearMap.sub_apply,LinearMap.sub_apply,
    LinearMap.mulLeft_apply,LinearMap.mulLeft_apply,map_sub,map_mul,map_X]
  exact congrArg (_ - ·) pderiv_map.symm

variable [DecidableEq R]

def differential (a b : R) (e : ℕ) :
    Derivation S (Full R J S i k) (Full R J S i k) :=
  MvPolynomial.mkDerivation S (fun x =>
    (Profile.parameter z ((fullShape J i k).owner x.1))^(e+1) •
      (if (fullShape J i k).std x.1 then (if b=x.2 then X (x.1,a) else 0)
       else (if a=x.2 then -X (x.1,b) else 0)))

lemma diff_X (a b : R) (e : ℕ) (l : FullLabel J i k) (t : R) :
    differential z a b e (X (l,t)) =
      (Profile.parameter z ((fullShape J i k).owner l))^(e+1) •
      (if (fullShape J i k).std l then (if b=t then X (l,a) else 0)
       else (if a=t then -X (l,b) else 0)) :=
  MvPolynomial.mkDerivation_X _ _ _

def theta (a b : R) (e : ℕ) : End S (Full R J S i k) :=
  (differential z a b e).toLinearMap - if a=b then 1 else 0

lemma theta_apply (a b : R) (e : ℕ) (v : Full R J S i k) :
    theta z a b e v = differential z a b e v - if a=b then v else 0 := by
  rw [theta,LinearMap.sub_apply]
  split <;> rfl

lemma map_diff (f : S →+* T) (a b : R) (e : ℕ) (v : Full R J S i k) :
    map f (differential z a b e v) = differential (f ∘ z) a b e (map f v) := by
  induction v using MvPolynomial.induction_on with
  | C x => rw [derivation_C,map_zero,map_C,derivation_C]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p x hp =>
    obtain ⟨l,t⟩ := x
    have he : map f (differential z a b e (X (l,t))) =
        differential (f ∘ z) a b e (X (l,t)) := by
      have h (o) : f (Profile.parameter z o) = Profile.parameter (f ∘ z) o := by
        cases o <;> simp [Profile.parameter]
      rw [diff_X,diff_X,←C_mul',map_mul,map_C,map_pow,h,C_mul']
      split_ifs <;> simp
    rw [Derivation.leibniz,map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      map_add,map_mul,map_mul,he,hp,map_X,smul_eq_mul,smul_eq_mul]

lemma map_theta (f : S →+* T) (a b : R) (e : ℕ) (v : Full R J S i k) :
    map f (theta z a b e v) = theta (f ∘ z) a b e (map f v) := by
  rw [theta_apply,theta_apply,map_sub,map_diff]
  split <;> simp

variable [Fintype R] [Algebra ℝ S]

lemma real_diff (a b : R) (e : ℕ) :
    differential (J:=J) (k:=k) z a b e =
    Current.differential (fullShape J i k).std (fullShape J i k).owner z
      (Current.unit a b) e := by
  apply MvPolynomial.derivation_ext
  rintro ⟨l,t⟩
  rw [diff_X,Current.diff_unit]

lemma real_theta (a b : R) (e : ℕ) (v : Full R J S i k) :
    theta z a b e v = Ambient.theta z a b e v := by
  rw [theta_apply,real_diff,Ambient.theta_apply,Current.polynomial_formula]
  by_cases h : a=b
  · subst a;simp [Current.unit,Matrix.trace]
  · simp [h,Current.unit,Matrix.trace]

end HaefligerThurston.HigherReal.Basic
