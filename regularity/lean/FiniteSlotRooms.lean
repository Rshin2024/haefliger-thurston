import FiniteSlotProduct
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Nested bounded open convex cells around prescribed compact supports

The ambient cells can be unbounded. Each enlargement is obtained by
covering the compact part with finitely many interiors of polytopes
and taking the convex hull of their combined vertices.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Set Filter Topology

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K U : Set E}

theorem polytope [FiniteDimensional ℝ E] (hk : IsCompact K) (hu : IsOpen U)
    (hc : Convex ℝ U) (e : K ⊆ U) :
    ∃ V : Set E, IsOpen V ∧ Convex ℝ V ∧ IsCompact (closure V) ∧ K ⊆ V ∧ closure V ⊆ U := by
  let b := {s : Finset E | convexHull ℝ (s : Set E) ⊆ U}
  let c := fun s : Finset E => interior (convexHull ℝ (s : Set E))
  have h : K ⊆ ⋃ i ∈ b, c i := by
    intro x hx
    obtain ⟨s,hs,hb⟩ := (convex_singleton x).exists_subset_interior_convexHull_finset_of_isCompact
      isCompact_singleton (hu.mem_nhdsSet.mpr (singleton_subset_iff.mpr (e hx)))
    exact mem_iUnion₂_of_mem hb (hs (mem_singleton _))
  obtain ⟨d,hd,hf,hg⟩ := hk.elim_finite_subcover_image (fun _ _ => isOpen_interior) h
  let S : Set E := ⋃ i ∈ d, (i : Set E)
  have hs : S.Finite := hf.biUnion (fun i _ => i.finite_toSet)
  have comp := hs.isCompact_convexHull ℝ
  have co : closure (interior (convexHull ℝ S)) ⊆ convexHull ℝ S :=
    closure_minimal interior_subset comp.isClosed
  refine ⟨_,isOpen_interior,(convex_convexHull ℝ S).interior,
    comp.of_isClosed_subset isClosed_closure co,hg.trans ?_,co.trans (convexHull_min ?_ hc)⟩
  · exact iUnion₂_subset (fun i hi => interior_mono
      (convexHull_mono (subset_iUnion₂_of_subset i hi (Subset.refl (i : Set E)))))
  exact iUnion₂_subset (fun i hi => (subset_convexHull ℝ (i : Set E)).trans (hd hi))

structure Rooms (I E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  cell : I → Set E
  opened : ∀ i, IsOpen (cell i)
  convex : ∀ i, Convex ℝ (cell i)
  occupied : ∀ i, (cell i).Nonempty
  separate : ∀ i j, i ≠ j → Disjoint (cell i) (cell j)

namespace Rooms

variable (D : Rooms I E)

def total := ⋃ i, D.cell i

lemma open_total : IsOpen D.total := isOpen_iUnion D.opened

lemma into (i : I) : D.cell i ⊆ D.total := subset_iUnion _ i

def enclosed (V D : Rooms I E) := ∀ i, closure (V.cell i) ⊆ D.cell i

lemma edge (i : I) : D.total ∩ closure (D.cell i) ⊆ D.cell i := by
  rintro z ⟨hz,he⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hz
  by_cases e : j = i
  · exact e ▸ hj
  obtain ⟨y,hy,hc⟩ := mem_closure_iff.mp he (D.cell j) (D.opened j) hj
  exact (disjoint_left.mp (D.separate j i e) hy hc).elim

variable [Finite I] {D V W : Rooms I E}

lemma enclosed.total (h : V.enclosed D) : closure V.total ⊆ D.total := by
  rw [Rooms.total,closure_iUnion_of_finite]
  exact iUnion_subset fun i => (h i).trans (D.into i)

variable [FiniteDimensional ℝ E]

theorem enlarge (D : Rooms I E) (hk : IsCompact K) (e : K ⊆ D.total) :
    ∃ V : Rooms I E, IsCompact (closure V.total) ∧ K ⊆ V.total ∧ V.enclosed D := by
  choose c hc using D.occupied
  let L := fun i => insert (c i) (K ∩ closure (D.cell i))
  have hs (i) : L i ⊆ D.cell i :=
    insert_subset (hc _) ((inter_subset_inter e (Subset.refl _)).trans (D.edge i))
  have hl (i) : IsCompact (L i) := (hk.inter_right isClosed_closure).insert _
  choose V ho hv hp he hi using fun i => polytope (hl i) (D.opened i) (D.convex i) (hs i)
  let W : Rooms I E := {
    cell := V
    opened := ho
    convex := hv
    occupied := fun i => ⟨c i,he i (mem_insert ..)⟩
    separate := fun i j h => (D.separate i j h).mono
      (subset_closure.trans (hi i)) (subset_closure.trans (hi j)) }
  refine ⟨W,?_,?_,hi⟩
  · rw [Rooms.total,closure_iUnion_of_finite]
    exact isCompact_iUnion hp
  intro x hx
  obtain ⟨i,h⟩ := mem_iUnion.mp (e hx)
  exact W.into i (he i (mem_insert_of_mem _ ⟨hx,subset_closure h⟩))

end Rooms
end HaefligerThurston.FiniteSlot
