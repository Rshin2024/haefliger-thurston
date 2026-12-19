import CellsBasic
import Mathlib.Topology.CWComplex.Classical.Subcomplex

/-! Continuity of glued lifts is tested on the closed cells and the base. -/
noncomputable section
namespace HaefligerThurston.Cells
open scoped unitInterval Topology
open Metric
open Topology Set RelCWComplex
variable {X E B : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace E] [TopologicalSpace B]
variable {C D : Set X} [RelCWComplex C D] {n d : ℕ}


lemma weak (g : X → E) (hb : ContinuousOn g D)
    (h : ∀ j (a : cell C j), ContinuousOn g (closedCell j a)) : ContinuousOn g C := by
  rw [continuousOn_iff_isClosed]
  intro s hs
  refine ⟨g ⁻¹' s ∩ C,?_,by simp⟩
  apply (RelCWComplex.closed C _ inter_subset_right).mpr
  constructor
  · intro j a
    rw [inter_assoc,inter_eq_self_of_subset_right (closedCell_subset_complex j a),inter_comm]
    exact (h _ _).preimage_isClosed_of_isClosed isClosed_closedCell hs
  rw [inter_assoc,inter_eq_self_of_subset_right (base_subset_complex (C:=C)),inter_comm]
  exact hb.preimage_isClosed_of_isClosed (isClosedBase C) hs

abbrev levels (C : Set X) {D} [RelCWComplex C D] (k : ℕ) : Set X :=
  (skeletonLT C k : Set X)


lemma level_continuous (g : X → E) (hb : ContinuousOn g D)
    (h : ∀ j < n, ∀ a : cell C j, ContinuousOn g (closedCell j a)) :
    ContinuousOn g (levels C n) := by
  apply weak (C:=(skeletonLT C n : Set X)) g hb
  intro j a
  rw [Subcomplex.closedCell_eq]
  have hj : (j:ℕ∞) < (n:ℕ∞) :=
    (congrArg (fun s : Set (cell C j) => a.val ∈ s) (skeletonLT_I C n j)).mp a.property
  exact h j (by exact_mod_cast hj) a.val

lemma previous {m : ℕ} (h : m < n) (a : cell C m) : closedCell m a ⊆ levels C n :=
  (closedCell_subset_skeletonLT m a).trans
    (skeletonLT_mono (by exact_mod_cast (show m+1 ≤ n from h)))

lemma misses (a : cell C n) : Disjoint (openCell n a) (levels C n) :=
  (skeletonLT C n).disjoint_openCell_subcomplex_of_not_mem (by simp [skeletonLT_I])

lemma next_level (C : Set X) {D} [RelCWComplex C D] (n : ℕ) :
    levels C n ∪ ⋃ a : cell C n, closedCell n a = levels C (n+1) := by
  unfold levels
  rw [Nat.cast_add,Nat.cast_one]
  exact skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ n

def characteristic (a : cell C n) : C(Cell n,X) :=
  ⟨fun z => map n a z.val,continuousOn_iff_continuous_domRestrict.mp
    (RelCWComplex.continuousOn n a)⟩

lemma via_disk (a : cell C n) (g : X → E) (f : C(Cell n,E))
    (h : ∀ z, g (characteristic a z) = f z) : ContinuousOn g (closedCell n a) := by
  let q : C(Cell n,↥(closedCell n a)) :=
    ⟨fun z => ⟨characteristic a z,z.val,z.property,rfl⟩,
      (characteristic a).continuous.subtype_mk _⟩
  have sur : Function.Surjective q := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  have he := q.continuous.isClosedMap.isQuotientMap q.continuous sur
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply he.continuous_iff.mpr
  exact f.continuous.congr fun z => (h z).symm

lemma boundary_previous (a : cell C n) (z : Skin n) :
    characteristic a (inc n z) ∈ levels C n :=
  cellFrontier_subset_skeletonLT _ a ⟨z.val,z.property,rfl⟩

end HaefligerThurston.Cells
