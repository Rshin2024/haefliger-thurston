import Range.SRaw
import Range.TBase
import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-! Reindex a raw integral tuple chain using a finite family of admissible words. -/
noncomputable section
namespace HTRange.S
open FiniteOrderTools.Refinement.Tuples
open FiniteOrderTools.AffinePlot.Stairs

variable {X J : Type} {p k B : ℕ}

private theorem coeff_standard (v : List X) :
    coeff v = FreeAbelianGroup.coeff v := by
  classical
  ext l
  simp [coeff, FreeAbelianGroup.coeff, Finsupp.single_apply]

/-- Zero coefficients permit enlargement of the indexing set beyond the support. -/
theorem expand_raw [Fintype J] (l : J → List X) (hl : Function.Injective l)
    (z : Raw X) (hz : ∀ v, coeff v z ≠ 0 → ∃ i, l i = v) :
    z = ∑ i, coeff (l i) z • word (l i) := by
  classical
  calc
    z = ∑ v ∈ z.support, coeff v z • word v := by
      simp_rw [coeff_standard]
      exact z.eq_sum_support_coeff_smul_of
    _ = ∑ v ∈ Finset.univ.image l, coeff v z • word v := by
      refine Finset.sum_subset ?_ ?_
      · intro v hv
        obtain ⟨i, hi⟩ := hz v (by rwa [coeff_standard, ← FreeAbelianGroup.mem_support_iff])
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
      · intro v _ h
        rw [coeff_standard, (FreeAbelianGroup.notMem_support_iff v z).mp h, zero_smul]
    _ = _ := Finset.sum_image hl.injOn

/-- A tuple containing the origin has zero anchor, even with repetitions. -/
theorem anchor_eq_zero_of_mem (V : Fin (k+1) → Addr p) (hv : 0 ∈ List.ofFn V) :
    anchor B V = 0 := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hv
  apply Prod.ext
  · change Finset.univ.inf' Finset.univ_nonempty (fun j => (V j).1) = 0
    apply Nat.eq_zero_of_le_zero
    exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (by simp [hi])
  · funext u
    unfold anchor
    dsimp
    apply Nat.eq_zero_of_le_zero
    exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (by simp [hi])

/-- The cube support conditions already give the tuple bounds of a shape. -/
theorem normalized_tuple (hB : 1 ≤ B) (v : List (Addr p)) (hl : v.length = k+1)
    (h0 : v.head? = some 0) (hv : ∀ z ∈ v, Legal B z ∧ z.1 ≤ 1) :
    ∃ V : Fin (k+1) → Addr p, List.ofFn V = v ∧ anchor B V = 0 ∧
      (∀ j, (V j).1 ≤ 1) ∧ (∀ j i, (V j).2 i ≤ B) := by
  have hmem : (0 : Addr p) ∈ v := by
    cases v with
    | nil => simp at h0
    | cons z zs =>
      have hz : z = 0 := Option.some.inj h0
      exact List.mem_cons.mpr (Or.inl hz.symm)
  obtain ⟨V, rfl⟩ := vector_of_length v hl
  have h (j) : Legal B (V j) ∧ (V j).1 ≤ 1 :=
    hv _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  refine ⟨V, rfl, anchor_eq_zero_of_mem V hmem, fun j => (h j).2, ?_⟩
  intro j i
  exact ((h j).1 i).trans ((Nat.pow_le_pow_right hB (h j).2).trans_eq (pow_one B))

theorem boundary_join_word (a : Addr p) (V : Fin (k+1) → Addr p) :
    boundary _ (reindex (join B a) (word (List.ofFn V))) =
      ∑ i : Fin (k+1), (-1:ℤ)^i.val •
        word (List.ofFn (fun j => join B a (V (i.succAbove j)))) := by
  rw [reindex_word, List.map_ofFn, boundary_word, vector_faces]
  rfl

end HTRange.S
