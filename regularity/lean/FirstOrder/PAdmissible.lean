import FirstOrder.PMatrix
import FirstOrder.PSplit

namespace HTFirst.Horizontal
open FiniteOrderTools.Assembly

/-- A bounded integer weight is a finite sum of constant weights on its level sets. -/
private theorem weight_mem {T G : Type} [AddCommGroup G] (A : AddSubgroup (T → G))
    (cut : ∀ x ∈ A, ∀ S : Set T, clip S x ∈ A)
    {N : ℕ} (a : T → ℤ) (ha : ∀ u, (a u).natAbs ≤ N) (y : T → G) (hy : y ∈ A) :
    (fun u => a u • y u) ∈ A := by
  classical
  let values := (Finset.range (2 * N + 1)).image (fun i : ℕ => (i : ℤ) - N)
  have mem (u : T) : a u ∈ values := by
    have bound := ha u
    exact Finset.mem_image.mpr ⟨(a u + N).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  have split : (fun u => a u • y u) = ∑ z ∈ values, z • clip {u | a u = z} y := by
    funext u
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (a u) (mem u)]
    · simp [clip_apply]
    · intro z _ hz
      simp [clip_apply, Ne.symm hz]
  rw [split]
  exact sum_mem fun z _ => A.zsmul_mem (cut y hy _) z

/-- Horizontal gather preserves a subgroup closed under masks and partial reindexing. -/
theorem gather_mem {T G : Type} [AddCommGroup G] (D : Horizontal T)
    (A : AddSubgroup (T → G)) (cut : ∀ x ∈ A, ∀ S : Set T, clip S x ∈ A)
    (pull : ∀ s : T → Option T, (∀ t, {u | s u = some t}.Finite) →
      ∀ x ∈ A, (fun u => (s u).elim 0 x) ∈ A)
    (x : T → G) (hx : x ∈ A) : D.gather x ∈ A := by
  obtain ⟨N, s, a, hs, ha, eq⟩ := D.gather_split x
  rw [eq]
  exact sum_mem fun i _ => weight_mem A cut (a i) (ha i) _ (pull (s i) (hs i) x hx)

end HTFirst.Horizontal
