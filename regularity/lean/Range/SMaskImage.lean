import Range.SMaskAtom
import Range.TChart
import Range.BMask

/-! Incoming images and the single root part of a refined partition. -/
noncomputable section
namespace HTRange.S
open FiniteTransport Metric

variable {p n d B : ℕ} {g : Grid p n d B} {s t : Shape p B} {ι : Type}

theorem part_image (hg : g.Good) (hB : 0 < B) (f : Arrow s t) (F : E n → E n)
    {P : Partition (g.K t.slots) ι} {j : ι} {a : Addr p}
    (ha : a ∈ t.slots) (hslot : g.slot a ⊆ P.part j)
    (hreg : ∃ W, P.region W = F '' g.K s.slots)
    (he : F '' g.K s.slots = g.K (f.map '' s.slots)) :
    (a ∈ f.map '' s.slots → P.part j ⊆ F '' g.K s.slots) ∧
    (a ∉ f.map '' s.slots → Disjoint (P.part j) (F '' g.K s.slots)) := by
  have he' : g.K (t.slots ∩ f.map '' s.slots) = F '' g.K s.slots := by
    rw [Set.inter_eq_self_of_subset_right (f.image_subset hB), he]
  rw [← he'] at hreg ⊢
  exact part_mask hg ha hslot (f.image_admissible hB) hreg

variable {P : Partition (g.K s.slots) ι}

/-- In a realized partition the mask of the root is a singleton of indices. -/
theorem root_part_singleton (h : (0 : Addr p) ∈ s.slots) (hreal : P.Realized)
    {W : Set ι} (hreg : P.region W = g.K (s.slots ∩ {0})) :
    ∃ j, W = {j} ∧ P.part j = g.K (s.slots ∩ {0}) := by
  rw [root_slot g h] at hreg ⊢
  have hc : g.center 0 ∈ g.slot 0 := mem_closedBall_self (pow_pos g.pos _).le
  obtain ⟨j,hj,hc'⟩ := (P.mem_region W).mp (hreg.symm ▸ hc)
  have hsub : g.slot 0 ⊆ P.part j :=
    (slot_dichotomy (P.split j) h).resolve_right fun hd => Set.disjoint_left.mp hd hc hc'
  have he : P.part j = g.slot 0 := by
    refine Set.Subset.antisymm ?_ hsub
    rw [← hreg]
    exact fun _ hx => (P.mem_region_iff hx W).mpr hj
  refine ⟨j,hreal.region_injective ?_,he⟩
  rw [P.region_singleton, he, hreg]

theorem root_part (h : (0 : Addr p) ∈ s.slots) (hreal : P.Realized)
    (hregRoot : ∃ W, P.region W = g.K (s.slots ∩ {0})) :
    ∃ j, P.part j = g.K (s.slots ∩ {0}) := by
  obtain ⟨_,hreg⟩ := hregRoot
  obtain ⟨j,_,he⟩ := root_part_singleton h hreal hreg
  exact ⟨j,he⟩

end HTRange.S
