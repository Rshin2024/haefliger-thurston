import InterpLiftBase

/-!
# Protecting the image of every moving slot

The complement of the word operator at a slot intertwines each current
with its specialization at zero. This relation is closed under products
in their original order, even when the currents do not commute.
-/
noncomputable section
namespace HaefligerThurston.Interpolation
open MvPolynomial

variable {k J Γ n W : Type} [Field k]

/-- Restrict a paired algebra by imposing a family of intertwining relations
on the first component. -/
private def intertwiners {A : Type} [Ring A] [Algebra k A]
    (S : Subalgebra k (A × k)) (φ : J → A →ₐ[k] A) (z : J → A) :
    Subalgebra k (A × k) where
  carrier := {x | x ∈ S ∧ ∀ j, z j * x.1 = φ j x.1 * z j}
  add_mem' := by
    intro a b ha hb
    refine ⟨S.add_mem ha.1 hb.1, fun j => ?_⟩
    rw [Prod.fst_add, map_add, mul_add, add_mul, ha.2 j, hb.2 j]
  mul_mem' := by
    intro a b ha hb
    refine ⟨S.mul_mem ha.1 hb.1, fun j => ?_⟩
    rw [Prod.fst_mul, map_mul, ← mul_assoc, ha.2 j, mul_assoc, hb.2 j, mul_assoc]
  algebraMap_mem' := by
    intro r
    refine ⟨S.algebraMap_mem _, fun j => ?_⟩
    change z j * algebraMap k A r = φ j (algebraMap k A r) * z j
    rw [AlgHom.commutes, Algebra.commutes]

variable [Fintype n] [DecidableEq n] [Fintype W] {L : ℕ}
    {g : Γ → Option J → Matrix n n k} {χ : Γ → k}
    {c : W → k} {w : W → Fin L → Γ}

private lemma Static.slot_image (h : Static g χ c w) (j : J) (x : Γ) :
    (∑ u, c u • slotWord (lifted g) (w u) j) * lifted g x (some j) =
    lifted g x (some j) := by
  have e := congrArg (constantMatrix J) (h.image {j} x)
  simpa only [words, block, Finset.sum_singleton, map_mul, map_sum, map_smul,
    map_list_prod, List.map_map, Function.comp_def, slotWord, lifted] using e

private lemma Static.slot_commute (h : Static g χ c w) (j : J) (i : Option J)
    (hi : i ≠ some j) (x : Γ) :
    Commute (1 - ∑ u, c u • slotWord (lifted g) (w u) j) (lifted g x i) := by
  apply Commute.sub_left (Commute.one_left _)
  apply Commute.sum_left
  intro u _
  apply Commute.smul_left
  apply Commute.list_prod_left
  intro a ha
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
  exact (h.commute _ _ hi.symm (w u r) x).map (constantMatrix J)

variable [DecidableEq J]

private lemma Static.intertwine_term (h : Static g χ c w) (j : J) (i : Option J)
    (x : Γ) (e : ℕ) :
    let z := 1 - ∑ u, c u • slotWord (lifted g) (w u) j
    z * (point k i ^ (e+1) • lifted g x i) =
    (specialize j 0).mapMatrix (point k i ^ (e+1) • lifted g x i) * z := by
  dsimp only
  have hmap (p : MvPolynomial J k) :
      (specialize j 0).mapMatrix (p • lifted g x i) =
        specialize j 0 p • lifted g x i := by
    ext r s
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, map_mul, lifted, constantMatrix, Algebra.ofId_apply, AlgHom.commutes]
  rw [hmap, map_pow]
  by_cases hi : i = some j
  · subst i
    rw [mul_smul_comm, sub_mul, one_mul, h.slot_image, sub_self, smul_zero]
    simp [point, specialize]
  · have he : specialize j (0 : MvPolynomial J k) (point k i) = point k i := by
      cases i with
      | none => simp [point]
      | some a =>
        have hne : a ≠ j := fun e => hi (congrArg some e)
        simp [point, specialize, Function.update_of_ne hne]
    rw [he]
    exact ((h.slot_commute j i hi x).smul_right _).eq

variable [Fintype J]

/-- All currents lie in a subalgebra in which simultaneous vanishing at the
coordinate hyperplanes forces every moving-slot word operator to act as one. -/
theorem Static.protect (h : Static g χ c w)
    (S : Subalgebra k (Matrix n n (MvPolynomial J k) × k))
    (hc : ContainsCurrents S (lifted g) χ) :
    ∃ T : Subalgebra k (Matrix n n (MvPolynomial J k) × k),
      T ≤ S ∧ ContainsCurrents T (lifted g) χ ∧
      ∀ V : Matrix n n (MvPolynomial J k), (V, (1 : k)) ∈ T →
        (∀ j : J, V.map (specialize j 0) = 0) →
        ∀ j : J, (∑ u, c u • slotWord (lifted g) (w u) j) * V = V := by
  let z := fun j => 1 - ∑ u, c u • slotWord (lifted g) (w u) j
  refine ⟨intertwiners S (fun j => (specialize j 0).mapMatrix) z,
    fun _ ha => ha.1, ?_, ?_⟩
  · intro x e
    refine ⟨hc x e, fun j => ?_⟩
    dsimp only
    rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => h.intertwine_term j i x e
  · intro V hV hv j
    have e := hV.2 j
    dsimp only [z] at e
    rw [AlgHom.mapMatrix_apply, hv, zero_mul, sub_mul, one_mul] at e
    exact (sub_eq_zero.mp e).symm

end HaefligerThurston.Interpolation
