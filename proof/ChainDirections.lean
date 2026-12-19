import ChainRules
import CutStart

/-! The data attached to each retained object. Frequencies and
reserved coordinates consume at most the nonvertical degree. -/
noncomputable section
namespace HaefligerThurston.Localize
open Fourier Fourier.Graph Smooth Prefix.Phase Module
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] {n m k p t j a : ℕ}

structure Label (ι : Type) (p : ℕ) where
  active : Prop
  axes : Finset (ι → ℤ)
  reserved : Finset ι
  walls : Markers ι p
  first : ι → Cuts p

namespace Label
variable (s : Label ι p)

abbrev Factors := ↥s.axes ⊕ ↥s.reserved

def row : s.Factors → Space ι
  | .inl x => freq x.val
  | .inr i => EuclideanSpace.single i.val 1

def span := Submodule.span ℝ (Set.range s.row)
def directions := s.spanᗮ

def budget (n : ℕ) := s.axes.card + s.reserved.card ≤ n

lemma axes_supported : Center.Supports (s.directions:Set (Space ι)) s.axes := by
  apply Center.Supports.orthogonal.mpr
  exact fun k hk => Submodule.subset_span ⟨.inl ⟨k,hk⟩,rfl⟩

lemma coordinate {x : Space ι} (hx : x ∈ s.directions) (i : ι) (e : i ∈ s.reserved) :
    x i = 0 := by
  have t : EuclideanSpace.single i 1 ∈ s.span := Submodule.subset_span
    ⟨.inr ⟨i,e⟩,rfl⟩
  have w := (Submodule.mem_orthogonal _ _).mp hx _ t
  simpa [EuclideanSpace.inner_single_left] using w

lemma nonzero (e : s.budget n) (u : n < Fintype.card ι) : s.directions ≠ ⊥ := by
  have a : Fintype.card s.Factors < finrank ℝ (Space ι) := by
    rw [finrank_euclideanSpace]
    simpa [Factors] using (show s.axes.card+s.reserved.card < Fintype.card ι from
      Nat.lt_of_le_of_lt e u)
  intro w
  have h : s.span = ⊤ := by
    rw [←Submodule.orthogonal_orthogonal s.span,←directions,w]
    simp
  exact a.not_ge (finrank_le_of_span_eq_top h)

structure Edge (s t : Label ι p) : Prop where
  sym : ∀ V, Center.Supports V s.axes → Center.Supports V t.axes
  smaller : t.reserved ⊆ s.reserved
  included : t.walls ⊆ s.walls
  fixed : ∀ i, i ∉ s.reserved → t.first i = s.first i

lemma identity : s.Edge s :=
  ⟨fun _ e => e,Finset.Subset.refl _,Set.Subset.rfl,fun _ _ => rfl⟩

lemma nested {s t : Label ι p} (e : s.Edge t) : s.directions ≤ t.directions := by
  have a : t.span ≤ s.span := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    cases v with
    | inl x => exact Center.Supports.orthogonal.mp (e.sym _ s.axes_supported) _ x.property
    | inr i => exact Submodule.subset_span ⟨.inr ⟨i.val,e.smaller i.property⟩,rfl⟩
  exact Submodule.orthogonal_le a

end Label
end HaefligerThurston.Localize
