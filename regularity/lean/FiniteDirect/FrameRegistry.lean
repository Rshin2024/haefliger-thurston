import FiniteDirect.Order
import FiniteDirect.FramePatchOverlap

/-!
# A finite closed cover carrying anchored inverses

Each base point lies in at least one patch. The choice of patch need
not be continuous. Near a point x all possible choices also contain x.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
namespace Front

variable {d : FramedCover n m X} {b : Buffer d} {x : X}


structure Registry (b : Buffer d) where
  κ : Type
  [finite : Fintype κ]
  area : κ → Set X
  closed : ∀ t, IsClosed (area t)
  p : κ → Patch n m
  fits : ∀ t x, x ∈ area t → (p t).Fits b x
  cover : ∀ x, ∃ t, x ∈ area t

attribute [instance] Registry.finite

namespace Registry
lemma exists_registry [CompactSpace X] [RegularSpace X] (b : Buffer d) :
    Nonempty (Registry b) := by
  classical
  choose p hp using Patch.neighborhood b
  choose V hv hcl hfit using fun x =>
    exists_mem_nhds_isClosed_subset (show {z | (p x).Fits b z} ∈ 𝓝 x from hp x)
  have hc : Set.univ ⊆ ⋃ x, interior (V x) :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hv x)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_interior) hc
  refine ⟨⟨↥s,fun t => V t.val,fun t => hcl t.val,
    fun t => p t.val,fun t z hz => hfit t.val hz,?_⟩⟩
  intro x
  obtain ⟨t,ht⟩ := mem_iUnion.mp (hs (mem_univ x))
  obtain ⟨hts,hxt⟩ := mem_iUnion.mp ht
  exact ⟨⟨t,hts⟩,interior_subset hxt⟩

variable (D : Registry b)

def pick (x : X) := (D.cover x).choose
lemma picked (x : X) : x ∈ D.area (D.pick x) := (D.cover x).choose_spec
def patch (x : X) := D.p (D.pick x)
lemma fits_here (x : X) : (D.patch x).Fits b x := D.fits _ _ (D.picked x)

lemma nearby (x : X) : ∀ᶠ y in 𝓝 x, ∀ t, y ∈ D.area t → x ∈ D.area t := by
  apply eventually_all.mpr
  intro t
  by_cases he : x ∈ D.area t
  · exact Eventually.of_forall fun _ _ => he
  · filter_upwards [(D.closed t).isOpen_compl.mem_nhds he] with y hy
    exact fun hj => (hy hj).elim

lemma near_pick (x : X) : ∀ᶠ y in 𝓝 x, x ∈ D.area (D.pick y) :=
  (D.nearby x).mono fun y hy => hy _ (D.picked y)

end Registry

end Front
end FiniteOrderTools.FiniteGerms
