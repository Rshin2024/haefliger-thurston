import ChainControl

/-! Two kinds of incidence on adding a cut coordinate. Constants on
cut deletions consume no variation or translation budget. -/
noncomputable section
namespace HaefligerThurston.Localize
open Fourier Fourier.Graph Smooth Prefix.Phase Module
open Refinement Refinement.Tuples Wall Finsupp
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] {n m k p t j a : ℕ}

variable {M : Type} [AddCommGroup M]
    {W : Paths.Left (Diagram.shape (Graph.act ι)) M}
    {R : DiagramFilling W p} {D : Gate ι p t}

variable [DecidableEq ι] [Nonempty ι]
namespace Control
variable (C : Control D R)

def labelAt (x : ι) (u : Cut.Index (Cuts p) R.Index) :=
  (C.label u.2).adjust x u.1.1 u.1.2

def rowTest (x : ι) (u : Cut.Index (Cuts p) R.Index) :=
  Cut.entry (Cut.height R.h) (portion D (C.labelAt x) (Cut.time R.stage) u)
    (Cut.height R.h u - 1)

omit [Nonempty ι] in
lemma old {i : R.Index} (x : ι) (b : Cuts p) (l : List (Cuts p)) (u : (C.label i).active)
    (e : Cut.height R.h ((b,l),i) ≤ p+2) :
    Terms (C.rowTest x ((b,l),i)) (C.price (R.stage i))
      (Cut.remove (Cut.line (b::l) (sign _ (b::l).length (R.X.row i)))) := by
  change l.length + R.h i ≤ p+2 at e
  by_cases d : R.h i = 0
  · rw [Paths.Left.row_zero R.X i d,map_zero,map_zero,map_zero]
    exact Terms.empty
  rw [sign_natural,sign_natural]
  apply Terms.signed
  apply (C.row i u (by omega)).change (Cut.remove.comp (Cut.line (b::l)))
  rintro _ ⟨j,n,a,h,⟨w,r,t,v⟩,rfl⟩
  rw [AddMonoidHom.comp_apply,Cut.line_one,Cut.remove_cons]
  refine ⟨((b,l),j),n,a,?_,⟨w,Label.change_edge _ _ _ r,t,v⟩,rfl⟩
  dsimp only [Cut.height]
  omega

lemma dropped {i : R.Index} (x : ι) (b : Cuts p) (l : List (Cuts p)) (u : (C.label i).active)
    {w : List (Cuts p)} (e : Refinement.Tuples.Face (b::l) w) :
    Terms (C.rowTest x ((b,l),i)) 1 (Cut.remove (Cut.line w (single i 1))) := by
  rw [Cut.line_one]
  cases w with
  | nil => rw [Cut.remove_nil];exact Terms.empty
  | cons d v =>
    rw [Cut.remove_cons]
    refine Terms.single ⟨((d,v),i),0,1,?_,
      ⟨u,(C.label i).drop_edge _ e,Paths.Near.self ..,D.unit _ _⟩,rfl⟩
    have h := e.length
    dsimp only [List.length_cons,Cut.height] at *
    omega

end Control
end HaefligerThurston.Localize
