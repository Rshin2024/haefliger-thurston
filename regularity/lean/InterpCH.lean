import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The Cayley–Hamilton step of interpolation

Take the product of the characteristic polynomial over all renamings.
Modulo the scalar Δ every factor becomes a pure power of X. Thus the
difference between the leading monomial and the product has coefficients
in Δ times the symmetric polynomials. Its evaluation lifts with character
zero, whereas the same matrix power lifts with character one.
-/

noncomputable section
namespace HaefligerThurston.Interpolation
open Polynomial
variable {k J n : Type} [Field k] [Fintype J] [DecidableEq J]
    [Fintype n] [DecidableEq n]

/-- The product over all permutations, retaining multiplicities. -/
def invariantCharpoly (V : Matrix n n (MvPolynomial J k)) :
    Polynomial (MvPolynomial J k) :=
  ∏ σ : Equiv.Perm J, V.charpoly.map (MvPolynomial.rename σ).toRingHom

theorem invariantCharpoly_monic (V : Matrix n n (MvPolynomial J k)) :
    (invariantCharpoly V).Monic := by
  exact monic_prod_of_monic _ _ fun _ _ => V.charpoly_monic.map _

theorem invariantCharpoly_natDegree (V : Matrix n n (MvPolynomial J k)) :
    (invariantCharpoly V).natDegree = Fintype.card n * Fintype.card (Equiv.Perm J) := by
  unfold invariantCharpoly
  rw [natDegree_prod_of_monic _ _ (fun _ _ => V.charpoly_monic.map _)]
  simp [V.charpoly_monic.natDegree_map, V.charpoly_natDegree_eq_dim, Nat.mul_comm]

theorem invariantCharpoly_rename (V : Matrix n n (MvPolynomial J k)) (τ : Equiv.Perm J) :
    (invariantCharpoly V).map (MvPolynomial.rename τ).toRingHom = invariantCharpoly V := by
  unfold invariantCharpoly
  rw [Polynomial.map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ ?_
  intro σ
  apply Polynomial.ext
  intro i
  simp only [Polynomial.coeff_map]
  exact MvPolynomial.rename_rename σ τ _

theorem invariantCharpoly_aeval (V : Matrix n n (MvPolynomial J k)) :
    aeval V (invariantCharpoly V) = 0 := by
  have hid : V.charpoly.map (MvPolynomial.rename (1 : Equiv.Perm J)).toRingHom =
      V.charpoly := by
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_map]
    exact MvPolynomial.rename_id_apply _
  have hdvd : V.charpoly ∣ invariantCharpoly V := by
    rw [← hid]
    exact Finset.dvd_prod_of_mem
      (fun σ : Equiv.Perm J => V.charpoly.map (MvPolynomial.rename σ).toRingHom)
      (Finset.mem_univ _)
  obtain ⟨g, hg⟩ := hdvd
  rw [hg, _root_.map_mul, Matrix.aeval_self_charpoly, zero_mul]

/-- In any quotient killing Δ, each permuted matrix vanishes. This
calculation also works when the quotient is the zero ring. -/
theorem invariantCharpoly_map_of_eq_zero {B : Type} [CommRing B]
    (Δ : MvPolynomial J k) (V : Matrix n n (MvPolynomial J k))
    (hΔ : ∀ σ : Equiv.Perm J, MvPolynomial.rename σ Δ = Δ)
    (hdiv : ∀ i j, Δ ∣ V i j)
    (f : MvPolynomial J k →+* B) (hf : f Δ = 0) :
    (invariantCharpoly V).map f = X ^ (invariantCharpoly V).natDegree := by
  rw [invariantCharpoly_natDegree, pow_mul]
  unfold invariantCharpoly
  rw [Polynomial.map_prod]
  have hfactor (σ : Equiv.Perm J) :
      (V.charpoly.map (MvPolynomial.rename σ).toRingHom).map f =
        X ^ Fintype.card n := by
    rw [Polynomial.map_map, ← Matrix.charpoly_map]
    have hzero : V.map (f.comp (MvPolynomial.rename σ).toRingHom) = 0 := by
      ext i j
      change f (MvPolynomial.rename σ (V i j)) = 0
      obtain ⟨b, hb⟩ := hdiv i j
      rw [hb, _root_.map_mul, hΔ, _root_.map_mul, hf, zero_mul]
    rw [hzero, Matrix.charpoly_zero]
  simp only [hfactor, Finset.prod_const, Finset.card_univ]

/-- Every coefficient of the leading monomial minus the orbit product
is Δ times a symmetric polynomial. -/
theorem invariantCharpoly_difference_coeff
    (Δ : MvPolynomial J k) (V : Matrix n n (MvPolynomial J k))
    (hΔ : ∀ σ : Equiv.Perm J, MvPolynomial.rename σ Δ = Δ)
    (hdiv : ∀ i j, Δ ∣ V i j) (i : ℕ) :
    ∃ q : MvPolynomial J k,
      (∀ σ : Equiv.Perm J, MvPolynomial.rename σ q = q) ∧
      (X ^ (invariantCharpoly V).natDegree - invariantCharpoly V).coeff i = Δ * q := by
  let p := X ^ (invariantCharpoly V).natDegree - invariantCharpoly V
  let f := Ideal.Quotient.mk (Ideal.span {Δ})
  have hf : f Δ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (dvd_refl Δ))
  have hzero : p.map f = 0 := by
    unfold p
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      invariantCharpoly_map_of_eq_zero Δ V hΔ hdiv f hf, sub_self]
  have hdvd : Δ ∣ p.coeff i := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f (p.coeff i) = 0
    rw [← Polynomial.coeff_map, hzero, Polynomial.coeff_zero]
  obtain ⟨q, hq⟩ := hdvd
  by_cases h : Δ = 0
  · refine ⟨0, fun σ => map_zero _, ?_⟩
    change p.coeff i = Δ * 0
    rw [hq, h, zero_mul, zero_mul]
  refine ⟨q, ?_, hq⟩
  intro σ
  have hp : p.map (MvPolynomial.rename σ).toRingHom = p := by
    unfold p
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, invariantCharpoly_rename]
  have hc : MvPolynomial.rename σ (p.coeff i) = p.coeff i := by
    change (MvPolynomial.rename σ).toRingHom (p.coeff i) = p.coeff i
    rw [← Polynomial.coeff_map, hp]
  rw [hq, _root_.map_mul, hΔ] at hc
  exact mul_left_cancel₀ h hc

omit [Fintype J] [DecidableEq J] in
/-- Coefficients with character zero remain of character zero on evaluating
a polynomial at a matrix that lifts with character one. -/
theorem aeval_zero_pair_mem
    (S : Subalgebra k (Matrix n n (MvPolynomial J k) × k))
    (V : Matrix n n (MvPolynomial J k)) (hV : (V, 1) ∈ S)
    (p : Polynomial (MvPolynomial J k))
    (hp : ∀ i, (algebraMap (MvPolynomial J k) (Matrix n n (MvPolynomial J k))
        (p.coeff i), 0) ∈ S) :
    (aeval V p, 0) ∈ S := by
  have heq : (aeval V p, (0 : k)) =
      ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i • V ^ i, (0 : k)) := by
    rw [Polynomial.aeval_eq_sum_range]
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [heq]
  apply S.sum_mem
  intro i _
  simpa only [Prod.pow_mk, Prod.mk_mul_mk, zero_mul, Algebra.smul_def] using
    S.mul_mem (hp i) (S.pow_mem hV i)

/-- The characteristic-polynomial finish. The field may have arbitrary
characteristic, and the index types may be empty. -/
theorem separator_of_symmetric_scalars
    (S : Subalgebra k (Matrix n n (MvPolynomial J k) × k))
    (Δ : MvPolynomial J k) (V : Matrix n n (MvPolynomial J k))
    (hΔ : ∀ σ : Equiv.Perm J, MvPolynomial.rename σ Δ = Δ)
    (hdiv : ∀ i j, Δ ∣ V i j) (hV : (V, 1) ∈ S)
    (hscalar : ∀ q : MvPolynomial J k,
      (∀ σ : Equiv.Perm J, MvPolynomial.rename σ q = q) →
      (algebraMap (MvPolynomial J k) (Matrix n n (MvPolynomial J k)) (Δ * q), 0) ∈ S) :
    (0, 1) ∈ S := by
  let d := (invariantCharpoly V).natDegree
  let p := X ^ d - invariantCharpoly V
  have hp : (aeval V p, 0) ∈ S := by
    apply aeval_zero_pair_mem S V hV p
    intro i
    obtain ⟨q, hq, heq⟩ := invariantCharpoly_difference_coeff Δ V hΔ hdiv i
    change p.coeff i = Δ * q at heq
    rw [heq]
    exact hscalar q hq
  have heval : aeval V p = V ^ d := by
    unfold p
    rw [_root_.map_sub, _root_.map_pow, aeval_X, invariantCharpoly_aeval, sub_zero]
  rw [heval] at hp
  simpa only [Prod.pow_mk, one_pow, Prod.mk_sub_mk, sub_self, sub_zero] using
    S.sub_mem (S.pow_mem hV d) hp

end HaefligerThurston.Interpolation
