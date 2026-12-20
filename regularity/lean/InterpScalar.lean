import InterpColumns
import InterpCH
import InterpSpecial

/-!
# Symmetric scalars and interpolation

We assume the same finite expression for the identity acts on every moving
component. No assumption of matrix density or pairwise distinct types is
needed in this step. The last theorem is the inductive step of interpolation.
-/
noncomputable section
namespace HaefligerThurston.Interpolation
open MvPolynomial
variable {k J A Γ W : Type} [Field k] [Fintype J] [DecidableEq J]
    [Ring A] [Algebra k A] [CharZero k] [Fintype W] [Nonempty W] {L : ℕ}

lemma all_words {g : Γ → Option J → A} (c : W → k) (w : W → Fin L → Γ)
    (hw : ∀ j, ∑ u, c u • slotWord g (w u) j = 1)
    (l : List J) (hl : l.Nodup) (all : ∀ j, j ∈ l) (σ : Equiv.Perm J) :
    (∑ a : J → W, (∏ j, c (a j)) • (l.map fun j => slotWord g (w (a j)) (σ j)).prod) = 1 := by
  have e := assignment_product k (fun j u => c u • slotWord g (w u) (σ j)) l hl all
  have eq (a : J → W) :
      (l.map fun j => c (a j) • slotWord g (w (a j)) (σ j)).prod =
        (∏ j, c (a j)) • (l.map fun j => slotWord g (w (a j)) (σ j)).prod :=
    scalar_product_full _ (fun j => c (a j)) l hl all
  simp_rw [eq, hw, List.prod_map_one] at e
  exact e

variable [Algebra (MvPolynomial J k) A] [IsScalarTower k (MvPolynomial J k) A]
    [Nonempty J] {S : Subalgebra k (A × k)} {g : Γ → Option J → A} {χ : Γ → k}

theorem ContainsCurrents.symmetric_scalar (h : ContainsCurrents S g χ)
    (hL : 0 < L) (c : W → k) (w : W → Fin L → Γ)
    (hw : ∀ j, ∑ u, c u • slotWord g (w u) j = 1)
    (q : MvPolynomial J k) (hs : ∀ σ : Equiv.Perm J, rename σ q = q) :
    (algebraMap (MvPolynomial J k) A (delta k J L * q), (0 : k)) ∈ S := by
  let l := (Finset.univ : Finset J).toList
  have hl : l.Nodup := Finset.nodup_toList _
  have all : ∀ j, j ∈ l := fun j => Finset.mem_toList.mpr (Finset.mem_univ j)
  let d := delta k J L * q
  let val := fun (a : J → W) (σ : Equiv.Perm J) =>
    (l.map fun j => slotWord g (w (a j)) (σ j)).prod
  let sc := fun a : J → W => ∏ j, c (a j)
  have hp : ∀ a, (sc a • d • (∑ σ, val a σ), (0:k)) ∈ S :=
    fun a => scale_pair_zero (h.permutation_sum hL q hs l hl all (fun j => w (a j))) (sc a)
  have hz := sum_pair_zero hp
  have commute (u : k) (x : A) : u • d • x = d • u • x := by
    rw [← IsScalarTower.algebraMap_smul (MvPolynomial J k) u, smul_comm,
        IsScalarTower.algebraMap_smul]
  have h1 (σ : Equiv.Perm J) : ∑ a, sc a • val a σ = 1 :=
    all_words c w hw l hl all σ
  have he :
      (∑ a, sc a • d • (∑ σ, val a σ)) =
      (Fintype.card (Equiv.Perm J) : k) • (algebraMap (MvPolynomial J k) A d) := by
    simp_rw [commute,←Finset.smul_sum]
    simp_rw [Finset.smul_sum (r := sc _)]
    rw [Finset.sum_comm]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, ← commute]
    rw [Algebra.smul_def d, mul_one]
  have hn : (Fintype.card (Equiv.Perm J) : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [he] at hz
  have e := scale_pair_zero hz (Fintype.card (Equiv.Perm J) : k)⁻¹
  simpa only [inv_smul_smul₀ hn] using e

end HaefligerThurston.Interpolation
