import InterpCH

/-!
# The Cayley–Hamilton step from scalar multiples of V

Multiply the monic identity on the right by V. Each coefficient acts only
on V, so it suffices to lift the corresponding scalar multiple of V with
character zero.
-/

noncomputable section
namespace HaefligerThurston.Interpolation
open Polynomial
variable {k J n : Type} [Field k] [Fintype J] [DecidableEq J]
    [Fintype n] [DecidableEq n]

omit [Fintype J] [DecidableEq J] in
/-- Lift an evaluated polynomial times V term by term. -/
theorem aeval_action_zero_pair_mem
    (S : Subalgebra k (Matrix n n (MvPolynomial J k) × k))
    (V : Matrix n n (MvPolynomial J k)) (hV : (V, 1) ∈ S)
    (p : Polynomial (MvPolynomial J k))
    (hp : ∀ i, (p.coeff i • V, 0) ∈ S) :
    (aeval V p * V, 0) ∈ S := by
  have heq : (aeval V p * V, (0 : k)) =
      ∑ i ∈ Finset.range (p.natDegree + 1), ((p.coeff i • V ^ i) * V, (0 : k)) := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul]
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [heq]
  apply S.sum_mem
  intro i _
  simpa only [Prod.pow_mk, Prod.mk_mul_mk, mul_zero, mul_smul_comm, smul_mul_assoc] using
    S.mul_mem (S.pow_mem hV i) (hp i)

/-- The scalar hypothesis is required only on the matrix V. -/
theorem separator_of_symmetric_action
    (S : Subalgebra k (Matrix n n (MvPolynomial J k) × k))
    (Δ : MvPolynomial J k) (V : Matrix n n (MvPolynomial J k))
    (hΔ : ∀ σ : Equiv.Perm J, MvPolynomial.rename σ Δ = Δ)
    (hdiv : ∀ i j, Δ ∣ V i j) (hV : (V, 1) ∈ S)
    (hscalar : ∀ q : MvPolynomial J k,
      (∀ σ : Equiv.Perm J, MvPolynomial.rename σ q = q) →
      ((Δ * q) • V, 0) ∈ S) :
    (0, 1) ∈ S := by
  let d := (invariantCharpoly V).natDegree
  let p := X ^ d - invariantCharpoly V
  have hp : (aeval V p * V, 0) ∈ S := by
    apply aeval_action_zero_pair_mem S V hV p
    intro i
    obtain ⟨q, hq, heq⟩ := invariantCharpoly_difference_coeff Δ V hΔ hdiv i
    change p.coeff i = Δ * q at heq
    rw [heq]
    exact hscalar q hq
  have heval : aeval V p * V = V ^ (d + 1) := by
    unfold p
    rw [_root_.map_sub, _root_.map_pow, aeval_X, invariantCharpoly_aeval, sub_zero, pow_succ]
  rw [heval] at hp
  simpa only [Prod.pow_mk, one_pow, Prod.mk_sub_mk, sub_self, sub_zero] using
    S.sub_mem (S.pow_mem hV (d + 1)) hp

end HaefligerThurston.Interpolation
