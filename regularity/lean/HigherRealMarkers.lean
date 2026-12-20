import HigherRealMarked

/-! Recovery of the actual direction-marker coefficient space and the
resulting concrete homogeneous CE embedding. -/

noncomputable section
namespace HaefligerThurston.Pinned.Marked
open Module MvPolynomial

variable {A R J : Type} [CommRing A] [Fintype R] (τ : Option J → Aˣ)

def weight (c : Option J) (a : CoeffVar R J →₀ ℕ) := ∑ j, a (m c j)

lemma euler_monomial (c : Option J) (a : CoeffVar R J →₀ ℕ) (s : A) :
    euler c (monomial a s) = (weight c a : A) • monomial a s := by
  rw [euler,LinearMap.sum_apply,weight,Nat.cast_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Op.unit,End.mul_apply,Op.M_apply,Op.D_apply,X_mul_pderiv_monomial,
    Nat.cast_smul_eq_nsmul]

lemma coeff_euler (c : Option J) (a : CoeffVar R J →₀ ℕ) (p : Coeff R J A) :
    coeff a (euler c p) = (weight c a : A) * coeff a p := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum,coeff_sum,Finset.sum_eq_single a]
  · simp [euler_monomial]
  · intro b _ hb
    simp [euler_monomial,hb]
  · intro ha
    have hz : coeff a p = 0 := not_not.mp (mt mem_support_iff.mpr ha)
    simp [hz]

lemma linear_markers [IsDomain A] [CharZero A] (p : Coeff R J A) :
    p ∈ Marked R τ ↔ ∀ a ∈ p.support, ∀ c, weight c a = 1 := by
  constructor
  · intro h a ha c
    have he := coeff_euler c a p
    rw [h c] at he
    have hz : coeff a p ≠ 0 := mem_support_iff.mp ha
    have h1 : (weight c a : A) = 1 := mul_right_cancel₀ hz (by rw [one_mul,he.symm])
    exact_mod_cast h1
  · intro h c
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    exact Eq.trans (Finset.sum_congr rfl fun a ha => by
      rw [euler_monomial,h a ha,Nat.cast_one,one_smul]) p.support_sum_monomial_coeff

variable [Fintype J]

def select (a : CoeffVar R J →₀ ℕ) : Marked R τ :=
  if h : ∀ c, weight c a = 1 then
    ⟨monomial a 1,fun c => by rw [euler_monomial,h c,Nat.cast_one,one_smul]⟩
  else 0

def project : Coeff R J A →ₗ[A] Marked R τ :=
  (basisMonomials _ A).constr A (select τ)

lemma project_monomial (a : CoeffVar R J →₀ ℕ) (s : A) (h : ∀ c, weight c a = 1) :
    (project τ (monomial a s)).val = monomial a s := by
  have he : monomial a s = s • (basisMonomials (CoeffVar R J) A) a := by
    rw [coe_basisMonomials,←map_smul,smul_eq_mul,mul_one]
  conv_lhs => rw [he]
  rw [map_smul,project,Basis.constr_basis,select,dite_eq_left h,Submodule.coe_smul]
  exact he.symm

lemma project_fixed [IsDomain A] [CharZero A] (p : Marked R τ) :
    project τ p.val = p := by
  apply Subtype.ext
  conv_lhs => rw [p.val.as_sum]
  rw [map_sum,Submodule.coe_sum]
  exact Eq.trans (Finset.sum_congr rfl fun a ha =>
    project_monomial τ a _ ((linear_markers τ p.val).mp p.property a ha))
      p.val.support_sum_monomial_coeff

variable {i k : ℕ} [DecidableEq R] (μ : DualLabels J ≃ Fin k)

def encode : Marked R τ →ₗ[A] Symbols R J A i k :=
  (Symbols.base μ).toLinearMap.comp (Marked R τ).subtype

def unpack : Symbols R J A i k →ₗ[A] CE.Chains A (K R (τ none : A)) (Marked R τ) :=
  CE.decode (Symbols.pull μ) (unmark (τ none)) (project τ)

lemma recover [IsDomain A] [CharZero A] (f : Fin i → K R (τ none : A)) (v : Marked R τ) :
    unpack τ μ (CE.ordered (Symbols.moving (τ none)) (encode τ μ) f v) = CE.pure A f v :=
  CE.decode_ordered (Symbols.pull μ (R:=R) (A:=A) (i:=i))
    (Symbols.moving (R:=R) (k:=k) (J:=J) (i:=i) (τ none)) (encode (R:=R) (i:=i) τ μ)
    (mark (τ none : A)) (Marked R τ).subtype (unmark (τ none)) (project τ)
    (unmark_mark (τ none)) (project_fixed τ)
    (fun j x => Symbols.pull_field μ j (mark (τ none : A) x))
    (fun w => Symbols.pull_base μ w.val) f v

end HaefligerThurston.Pinned.Marked
