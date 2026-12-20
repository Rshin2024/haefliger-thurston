import Range.SMaskAddr
import Range.SMaskSplit
import Range.SRaw
import Mathlib.Data.List.OfFn

/-! Side and bottom clopens for the finite incidence tests. -/
noncomputable section
namespace HTRange.S
open FiniteTransport Metric

variable {p n d B : ℕ} {g : Grid p n d B} {s : Shape p B}

theorem outside_iff_sideSet (s : Shape p B) (a : Addr p) :
    Outside B (List.ofFn fun v => join B a (s.V v)) ↔
      ∃ i e, e ≤ 1 ∧ a ∈ sideSet s i e := by
  constructor
  · rintro ⟨i,e,he,h⟩
    exact ⟨i,e,he,fun v => h _ ((List.mem_ofFn' _ _).mpr ⟨v,rfl⟩)⟩
  · rintro ⟨i,e,he,h⟩
    refine ⟨i,e,he,?_⟩
    intro u hu
    obtain ⟨v,rfl⟩ := (List.mem_ofFn' _ _).mp hu
    exact h v

theorem side_split (hg : g.Good) (hB : 0 < B) (s : Shape p B) (i : Fin p)
    (e : ℕ) (he : e ≤ 1) :
    Split (g.K s.slots) (g.K (s.slots ∩ sideSet s i e)) :=
  mask_split hg (fun _ h => h.1) (sideSet_admissible hB s i e he)

theorem root_split (hg : g.Good) (s : Shape p B) :
    Split (g.K s.slots) (g.K (s.slots ∩ {0})) :=
  mask_split hg (fun _ h => h.1) (root_admissible p B)

theorem root_slot (g : Grid p n d B) (h : (0 : Addr p) ∈ s.slots) :
    g.K (s.slots ∩ {0}) = g.slot 0 := by
  have he : s.slots ∩ {0} = ({0} : Set (Addr p)) :=
    Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr h)
  rw [he, Grid.K]
  simp [Grid.slot]

/-- Reading any point of an occupied slot determines membership in the mask. -/
theorem slot_mem_mask (hg : g.Good) {M : Set (Addr p)} (hM : Admissible B M)
    {a : Addr p} (ha : a ∈ s.slots) {x : E n} (hx : x ∈ g.slot a) :
    x ∈ g.K (s.slots ∩ M) ↔ a ∈ M := by
  refine ⟨fun h => Classical.byContradiction fun hnot => ?_, fun h => slot_subset (g := g) (a := a) (U := s.slots ∩ M) ⟨ha,h⟩ hx⟩
  exact Set.disjoint_left.mp (hg.split s.slots M (fun _ h => h.1) hM) h
    (slot_subset (g := g) (a := a) (U := s.slots \ M) ⟨ha,hnot⟩ hx)

def sTests (g : Grid p n d B) (s : Shape p B) : Set (Set (E n)) :=
  insert (g.K s.slots) (insert (g.K (s.slots ∩ {0}))
    (Set.range fun k : Fin p × Fin 2 => g.K (s.slots ∩ sideSet s k.1 k.2.val)))

theorem sTests_finite (g : Grid p n d B) (s : Shape p B) : (sTests g s).Finite :=
  ((Set.finite_range _).insert _).insert _

theorem sTests_full (g : Grid p n d B) (s : Shape p B) :
    g.K s.slots ∈ sTests g s := Or.inl rfl

theorem sTests_root (g : Grid p n d B) (s : Shape p B) :
    g.K (s.slots ∩ {0}) ∈ sTests g s := Or.inr (Or.inl rfl)

theorem sTests_side (g : Grid p n d B) (s : Shape p B) (i : Fin p) (e : ℕ) (he : e ≤ 1) :
    g.K (s.slots ∩ sideSet s i e) ∈ sTests g s :=
  Or.inr (Or.inr ⟨(i,⟨e,Nat.lt_succ_of_le he⟩),rfl⟩)

theorem sTests_split (hg : g.Good) (hB : 0 < B) (s : Shape p B) :
    ∀ S ∈ sTests g s, Split (g.K s.slots) S := by
  rintro S (rfl | rfl | ⟨⟨i,e⟩,rfl⟩)
  · refine ⟨Set.Subset.rfl, ?_⟩
    simpa using (isClopen_univ : IsClopen (Set.univ : Set (g.K s.slots)))
  · exact root_split hg s
  · exact side_split hg hB s i e.val (Nat.le_of_lt_succ e.isLt)

end HTRange.S
