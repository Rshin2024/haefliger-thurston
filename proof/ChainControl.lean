import ChainLabels

/-! Record the support, degree and time of each actor occurrence
in the matrix of a filling. The estimate is kept before taking paths. -/
noncomputable section
namespace HaefligerThurston.Localize
open Fourier Fourier.Graph Smooth Prefix.Phase Module
open Refinement Refinement.Tuples Wall Finsupp
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] {n m k p t j a : ℕ}

variable {M : Type} [AddCommGroup M]
    {W : Paths.Left (Diagram.shape (Graph.act ι)) M}
    {R : DiagramFilling W p} {D : Gate ι p t}


namespace Label
variable (s : Label ι p)

def symmetry := (Submodule.span ℝ (Set.range (fun x : ↥s.axes => freq x.val)))ᗮ

lemma supports : Center.Supports (s.symmetry:Set (Space ι)) s.axes :=
  Center.Supports.orthogonal.mpr (fun x hx => Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩)

lemma available : s.directions ≤ s.symmetry := by
  apply Submodule.orthogonal_le
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact Submodule.subset_span ⟨.inl x,rfl⟩

end Label

def portion (D : Gate ι p t) (s : I → Label ι p) (f : I → ℕ) (i j : I) (n : ℕ)
    (a : Gauge.Tag ι) :=
  (s j).active ∧ (s i).Edge (s j) ∧ Paths.Near 1 (f i) (f j) ∧
    D.moves (f i) (s i).symmetry n a

def bounded (D : Gate ι p t) (s : R.Index → Label ι p) (a : ℕ) (i : R.Index) :=
  Terms (Cut.entry R.h (portion D s R.stage i) (R.h i-1)) a (R.X.row i)

structure Control (D : Gate ι p t) (R : DiagramFilling W p) where
  label : R.Index → Label ι p
  price : ℕ → ℕ
  mono : Monotone price
  root : (label R.root).active
  start : ∀ j, (label R.root).first j = primary p
  budget : ∀ i, (label i).budget (R.h i)
  row : ∀ i, (label i).active → R.h i ≤ p+2 → bounded (R:=R) D label (price (R.stage i)) i

namespace Control
variable (C : Control D R)

lemma travels {i j : R.Index} (u : (C.label i).active) (e : R.h i ≤ p+2)
    (v : j ∈ (R.X.row i).support) :
    (C.label j).active ∧ (C.label i).Edge (C.label j) := by
  have a := Cut.supported_entry (R:=fun j => (C.label j).active ∧ (C.label i).Edge (C.label j))
    (fun _ _ _ h => ⟨h.1,h.2.1⟩) (C.row i u e)
  exact Cut.over_iff.mp a _ v

def covers (d : Set ι) := ∀ i, (C.label i).Protected d

end Control
end HaefligerThurston.Localize
