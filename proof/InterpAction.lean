import InterpScalar
import InterpConditions

/-! Only the common column action on a single right factor is needed.
This permits a direct induction when some representations contain the
trivial module. -/
noncomputable section
namespace HaefligerThurston.Interpolation
open MvPolynomial
variable {k J A Γ W : Type} [Field k] [Fintype J] [DecidableEq J] [Ring A]
    [Algebra k A] [CharZero k] [Fintype W] [Nonempty W] {L : ℕ}

omit [Algebra k A] [CharZero k] [Fintype J] [DecidableEq J] in
lemma prod_fix (f : J → A) (v : A) (h : ∀ j, f j * v = v) (l : List J) :
    (l.map f).prod * v = v := by
  induction l with
  | nil => simp
  | cons j l ih => rw [List.map_cons,List.prod_cons,mul_assoc,ih,h]

lemma all_words_on {g : Γ → Option J → A} (c : W → k) (w : W → Fin L → Γ)
    (v : A) (hw : ∀ j, (∑ u, c u • slotWord g (w u) j) * v = v)
    (l : List J) (hl : l.Nodup) (all : ∀ j, j ∈ l) (σ : Equiv.Perm J) :
    (∑ a : J → W, (∏ j, c (a j)) • (l.map fun j => slotWord g (w (a j)) (σ j)).prod) * v = v := by
  have e := assignment_product k (fun j u => c u • slotWord g (w u) (σ j)) l hl all
  have eq (a : J → W) :
      (l.map fun j => c (a j) • slotWord g (w (a j)) (σ j)).prod =
        (∏ j, c (a j)) • (l.map fun j => slotWord g (w (a j)) (σ j)).prod :=
    scalar_product_full _ (fun j => c (a j)) l hl all
  simp_rw [eq] at e
  rw [e]
  exact prod_fix _ v (fun j => hw (σ j)) l
variable [Algebra (MvPolynomial J k) A] [IsScalarTower k (MvPolynomial J k) A]
    [Nonempty J] {S : Subalgebra k (A × k)} {g : Γ → Option J → A} {χ : Γ → k}

theorem ContainsCurrents.symmetric_action (h : ContainsCurrents S g χ)
    (hL : 0 < L) (c : W → k) (w : W → Fin L → Γ)
    (v : A) (hv : (v,(1:k)) ∈ S)
    (hw : ∀ j, (∑ u, c u • slotWord g (w u) j) * v = v)
    (q : MvPolynomial J k) (hs : ∀ σ : Equiv.Perm J, rename σ q = q) :
    ((delta k J L * q) • v, (0 : k)) ∈ S := by
  let l := (Finset.univ : Finset J).toList
  have hl : l.Nodup := Finset.nodup_toList _
  have all : ∀ j, j ∈ l := fun j => Finset.mem_toList.mpr (Finset.mem_univ j)
  let d := delta k J L * q
  let val := fun (a : J → W) (σ : Equiv.Perm J) =>
    (l.map fun j => slotWord g (w (a j)) (σ j)).prod
  let sc := fun a : J → W => ∏ j, c (a j)
  have hp : ∀ a, (sc a • d • (∑ σ, val a σ), (0:k)) ∈ S :=
    fun a => scale_pair_zero (h.permutation_sum hL q hs l hl all (fun j => w (a j))) (sc a)
  have hz := S.mul_mem (sum_pair_zero hp) hv
  rw [Prod.mk_mul_mk,zero_mul] at hz
  have commute (u : k) (x : A) : u • d • x = d • u • x := by
    rw [← IsScalarTower.algebraMap_smul (MvPolynomial J k) u, smul_comm,
        IsScalarTower.algebraMap_smul]
  have h1 (σ : Equiv.Perm J) : (∑ a, sc a • val a σ) * v = v :=
    all_words_on c w v hw l hl all σ
  have he :
      (∑ a, sc a • d • (∑ σ, val a σ)) * v =
      (Fintype.card (Equiv.Perm J) : k) • (d • v) := by
    simp_rw [commute,←Finset.smul_sum]
    simp_rw [Finset.smul_sum (r := sc _)]
    rw [Finset.sum_comm]
    rw [smul_mul_assoc,Finset.sum_mul]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
  have hn : (Fintype.card (Equiv.Perm J) : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [he] at hz
  have e := scale_pair_zero hz (Fintype.card (Equiv.Perm J) : k)⁻¹
  simpa only [inv_smul_smul₀ hn] using e

end HaefligerThurston.Interpolation
