import Range.SMask

/-! Reading an entire realized part from a single ordinary address. -/
noncomputable section
namespace HTRange.S
open FiniteTransport Metric

variable {p n d B : ℕ} {g : Grid p n d B} {s : Shape p B}
    {ι : Type} {P : Partition (g.K s.slots) ι} {j : ι} {a : Addr p}

private theorem region_index {x : E n} (hx : x ∈ P.part j) (S : Set ι) :
    x ∈ P.region S ↔ j ∈ S := by
  constructor
  · intro h
    obtain ⟨l,hl,hxl⟩ := Set.mem_iUnion₂.mp h
    have hj : j = l := Classical.byContradiction fun hne =>
      Set.disjoint_left.mp (P.pair hne) hx hxl
    exact hj.symm ▸ hl
  · intro hj
    exact Set.mem_iUnion₂.mpr ⟨j,hj,hx⟩

/-- A mask known to be a union of pieces can be read at the chosen address. -/
theorem part_mask_iff (hg : g.Good) (ha : a ∈ s.slots) (hslot : g.slot a ⊆ P.part j)
    {M : Set (Addr p)} (hM : Admissible B M) {S : Set ι}
    (hS : P.region S = g.K (s.slots ∩ M)) : j ∈ S ↔ a ∈ M := by
  have hcen : g.center a ∈ g.slot a := mem_closedBall_self (pow_pos g.pos _).le
  rw [← region_index (hslot hcen) S, hS]
  exact slot_mem_mask hg hM ha hcen

theorem part_mask (hg : g.Good) (ha : a ∈ s.slots) (hslot : g.slot a ⊆ P.part j)
    {M : Set (Addr p)} (hM : Admissible B M)
    (hR : ∃ S, P.region S = g.K (s.slots ∩ M)) :
    (a ∈ M → P.part j ⊆ g.K (s.slots ∩ M)) ∧
    (a ∉ M → Disjoint (P.part j) (g.K (s.slots ∩ M))) := by
  obtain ⟨S,hS⟩ := hR
  have hj := part_mask_iff hg ha hslot hM hS
  rw [← hS]
  exact ⟨fun h _ hx => (region_index hx S).mpr (hj.mpr h),
    fun h => Set.disjoint_left.mpr fun _ hx h' => h (hj.mp ((region_index hx S).mp h'))⟩

/-- On any refinement of the specified tests, a root part is one whole slot
and a part detected on an outside side lies entirely on that same side. -/
theorem part_classify (hg : g.Good) (hB : 0 < B) (hP : P.Realized)
    (hR : ∀ A ∈ sTests g s, ∃ S, P.region S = A) (j : ι) :
    ∃ a ∈ s.slots, g.slot a ⊆ P.part j ∧
      ((a = 0 ∧ P.part j = g.slot 0) ∨
        (a ≠ 0 ∧ Disjoint (P.part j) (g.K (s.slots ∩ {0})))) ∧
      (Outside B (List.ofFn fun v => join B a (s.V v)) →
        ∃ i e, e ≤ 1 ∧ P.part j ⊆ g.K (s.slots ∩ sideSet s i e)) := by
  obtain ⟨a,ha,hslot⟩ := exists_slot (P.split j) (hP j)
  refine ⟨a,ha,hslot,?_,?_⟩
  · have hr := part_mask hg ha hslot (root_admissible p B) (hR _ (sTests_root g s))
    by_cases he : a = 0
    · subst a
      have hsub := hr.1 rfl
      rw [root_slot g ha] at hsub
      exact Or.inl ⟨rfl, Set.Subset.antisymm hsub hslot⟩
    · exact Or.inr ⟨he, hr.2 he⟩
  · intro ho
    obtain ⟨i,e,he,hside⟩ := (outside_iff_sideSet s a).mp ho
    exact ⟨i,e,he,(part_mask hg ha hslot (sideSet_admissible hB s i e he)
      (hR _ (sTests_side g s i e he))).1 hside⟩

end HTRange.S
