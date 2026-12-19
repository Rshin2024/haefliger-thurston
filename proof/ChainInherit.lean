import ChainCertificate

/-! Uniform support tests imply inheritance of every translation
symmetry at each retained incidence. -/
noncomputable section
namespace HaefligerThurston.Localize
open Smooth Fourier Fourier.Tower Fourier.Tower.Round Wall
open Refinement Refinement.Tuples Finsupp Telescope
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n m k p t a r : ℕ} {b : Bootstrap.Parameters} {Q : Plan ι b} {τ : Trace Q J} {ν : J}
    {D : Gate ι Q.d t} {V : Set (Space ι)}


def plain (p : ℕ) (f : Frame ι) (i : f.index) : Label ι p where
  active := i∈f.kept
  axes := f.axes i
  reserved := ∅
  walls := ∅
  first _ := Graph.primary p

namespace Certificate
variable (c : Certificate τ ν D)

def passes (D : Gate ι Q.d t) (n : ℕ) (s : Label ι Q.d) (f : Frame ι)
    (j : f.index) (m : ℕ) (y : Gauge.Tag ι) :=
  j∈f.kept ∧ s.Edge (plain _ f j) ∧ D.moves n s.symmetry m y

lemma inherited {f : Frame ι} {x : f.index →₀ Gauge.Tag ι} {s : Label ι Q.d}
    (root : ∀ j, s.first j = Graph.primary Q.d)
    (u : ∀ V, Center.Supports V s.axes → c.budget n V k (Diagram.labels f V) x)
    (g : x ∈ graded (Diagram.shape (Graph.act ι)) f.h m) :
    Terms (Cut.entry f.h (passes (Q:=Q) D n s f) m) (Gauge.cost τ (ν,k)) x := by
  apply Homogeneous.active_only (c.exact_input (u _ s.supports) g (Wall.depth g))
  rintro i hi d z a ⟨_,w,b⟩
  have e : s.Edge (plain _ f i) :=
    ⟨fun V hv => (c.retained (u V hv) _ hi).2,
      Finset.empty_subset _,Set.empty_subset _,fun j _ => (root j).symm⟩
  exact ⟨i,d,z,a,⟨w.1,e,b⟩,rfl⟩

end Certificate
end HaefligerThurston.Localize
