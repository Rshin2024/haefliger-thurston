import Range.BSplit

/-! Boolean operations on spatial partitions. -/
noncomputable section
namespace HTRange
open FiniteTransport

variable {n : ℕ} {U W V : Set (E n)} {ι : Type}

namespace Split

theorem univ (U : Set (E n)) : Split U U := by
  refine ⟨Set.Subset.rfl, ?_⟩
  have he : (Subtype.val ⁻¹' U : Set U) = Set.univ := Set.eq_univ_of_forall fun x => x.property
  rw [he]
  exact isClopen_univ

theorem empty (U : Set (E n)) : Split U ∅ :=
  ⟨Set.empty_subset _, isClopen_empty⟩

theorem compl (h : Split U W) : Split U (U \ W) := by
  refine ⟨Set.sdiff_subset, ?_⟩
  have he : (Subtype.val ⁻¹' (U \ W) : Set U) = (Subtype.val ⁻¹' W : Set U)ᶜ := by
    ext x
    exact and_iff_right x.property
  rw [he]
  exact h.clopen.compl

theorem inter (h : Split U W) (g : Split U V) : Split U (W ∩ V) :=
  ⟨Set.inter_subset_left.trans h.sub, h.clopen.inter g.clopen⟩

theorem union (h : Split U W) (g : Split U V) : Split U (W ∪ V) :=
  ⟨Set.union_subset h.sub g.sub, h.clopen.union g.clopen⟩

end Split

namespace Partition
variable (P : Partition U ι) {x : E n} {i j : ι}

theorem mem_region (s : Set ι) : x ∈ P.region s ↔ ∃ i ∈ s, x ∈ P.part i := by
  simp only [region, Set.mem_iUnion]
  constructor <;> rintro ⟨i, hi, hx⟩ <;> exact ⟨i, hi, hx⟩

theorem region_sub (s : Set ι) : P.region s ⊆ U := by
  intro a ha
  obtain ⟨j, _, hj⟩ := (P.mem_region s).mp ha
  exact (P.split j).sub hj

theorem unique (hi : x ∈ P.part i) (hj : x ∈ P.part j) : i = j := by
  by_contra h
  exact Set.disjoint_left.mp (P.pair h) hi hj

theorem mem_region_iff (hi : x ∈ P.part i) (s : Set ι) : x ∈ P.region s ↔ i ∈ s := by
  rw [P.mem_region]
  constructor
  · rintro ⟨j,hj,hx⟩
    exact (P.unique hi hx).symm ▸ hj
  · exact fun h => ⟨i,h,hi⟩

theorem region_empty : P.region ∅ = ∅ := by simp [region]

theorem region_univ : P.region Set.univ = U := by
  ext x
  exact ⟨fun hx => P.region_sub _ hx, fun hx => by
    obtain ⟨i,hi⟩ := P.cover x hx
    exact (P.mem_region_iff hi _).mpr (Set.mem_univ i)⟩

theorem region_singleton (i : ι) : P.region {i} = P.part i := by simp [region]

theorem region_mono {s t : Set ι} (h : s ⊆ t) : P.region s ⊆ P.region t := by
  intro a ha
  obtain ⟨i,hi,hx⟩ := (P.mem_region s).mp ha
  exact (P.mem_region_iff hx t).mpr (h hi)

theorem region_inter (s t : Set ι) : P.region (s ∩ t) = P.region s ∩ P.region t := by
  ext x
  by_cases hx : x ∈ U
  · obtain ⟨i,hi⟩ := P.cover x hx
    simp only [Set.mem_inter_iff, P.mem_region_iff hi]
  exact iff_of_false (fun e => hx (P.region_sub _ e)) (fun e => hx (P.region_sub _ e.1))

theorem region_compl (s : Set ι) : P.region sᶜ = U \ P.region s := by
  ext x
  by_cases hx : x ∈ U
  · obtain ⟨i,hi⟩ := P.cover x hx
    simp only [Set.mem_sdiff, P.mem_region_iff hi, hx, true_and, Set.mem_compl_iff]
  exact iff_of_false (fun e => hx (P.region_sub _ e)) (fun e => hx e.1)

theorem region_split (s : Set ι) : Split U (P.region s) := by
  have ho (t : Set ι) : IsOpen (Subtype.val ⁻¹' P.region t : Set U) := by
    rw [region, Set.preimage_iUnion]
    refine isOpen_iUnion fun i => ?_
    rw [Set.preimage_iUnion]
    exact isOpen_iUnion fun _ => (P.split i).clopen.isOpen
  refine ⟨P.region_sub s, isOpen_compl_iff.mp ?_, ho s⟩
  have he : (Subtype.val ⁻¹' P.region s : Set U)ᶜ = Subtype.val ⁻¹' P.region sᶜ := by
    rw [P.region_compl]
    ext x
    exact (and_iff_right x.property).symm
  rw [he]
  exact ho _

end Partition
end HTRange
