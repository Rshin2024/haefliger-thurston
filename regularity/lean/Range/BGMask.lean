import Range.BSplit

/-! The retained child regions over a parent mask, including unused child atoms. -/
noncomputable section
namespace HTRange.Partition
open FiniteTransport

variable {n : ℕ} {U V W : Set (E n)} {ι κ τ : Type}

private theorem mem_transfer_region (Q : Partition V κ) (m : Set ι → Set κ)
    (hu : ∀ s, m s = ⋃ i ∈ s, m {i}) (s : Set ι) (x : E n) :
    x ∈ Q.region (m s) ↔ ∃ i ∈ s, x ∈ Q.region (m {i}) := by
  rw [hu s]
  simp only [region, Set.mem_iUnion]
  constructor
  · rintro ⟨j, ⟨i, hi, h⟩, hx⟩
    exact ⟨i, hi, j, h, hx⟩
  · rintro ⟨i, hi, j, h, hx⟩
    exact ⟨j, ⟨i, hi, h⟩, hx⟩

/-- A child is retained on a parent mask exactly when it is used and lies
in the corresponding region of the parent. -/
theorem transfer_regions (P : Partition U ι) (Q : Partition V κ) (m : Set ι → Set κ)
    (hn : ∀ i, Q.region (m {i}) ⊆ P.part i)
    (hu : ∀ s, m s = ⋃ i ∈ s, m {i}) (s : Set ι) :
    Q.region (m s) = Q.region (m Set.univ) ∩ P.region s := by
  ext x
  rw [Set.mem_inter_iff, mem_transfer_region Q m hu, mem_transfer_region Q m hu]
  constructor
  · rintro ⟨i, hi, hx⟩
    exact ⟨⟨i, Set.mem_univ _, hx⟩, Set.mem_iUnion.mpr
      ⟨i, Set.mem_iUnion.mpr ⟨hi, hn i hx⟩⟩⟩
  · rintro ⟨⟨i, _, hx⟩, hy⟩
    simp only [region, Set.mem_iUnion] at hy
    obtain ⟨j, hj, hjx⟩ := hy
    have he : i = j := by
      by_contra h
      exact Set.disjoint_left.mp (P.pair h) (hn i hx) hjx
    exact ⟨i, he.symm ▸ hj, hx⟩

/-- The intersection description composes even if neither arrow uses all
of its target atoms. -/
theorem transfer_regions_comp (P : Partition U ι) (Q : Partition V κ) (R : Partition W τ)
    (m : Set ι → Set κ) (l : Set κ → Set τ)
    (hm : ∀ s, Q.region (m s) = Q.region (m Set.univ) ∩ P.region s)
    (hl : ∀ t, R.region (l t) = R.region (l Set.univ) ∩ Q.region t)
    (s : Set ι) :
    R.region (l (m s)) = R.region (l (m Set.univ)) ∩ P.region s := by
  rw [hl (m s), hm s, hl (m Set.univ), Set.inter_assoc]

end HTRange.Partition
