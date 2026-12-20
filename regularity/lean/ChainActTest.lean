import ChainTests

/-! Transport of the exact support condition, the stage bound,
and the degree for every individual term of an acted column. -/
noncomputable section
namespace HaefligerThurston.Localize
open Fourier Fourier.Graph Smooth Prefix.Phase Module
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] {n m k p t j a : ℕ}

open Wall Refinement Refinement.Tuples Finsupp Diagram.Grid
variable [DecidableEq ι] [Nonempty ι] {D : Gate ι p t}
variable {R : DiagramFilling (acting ι) p} {l : List (Cuts p)}
    {z : Graph.Chains ι} {r b u : ℕ}

namespace Control
variable (C : Control D R) {i : R.Index} {x : ι}

omit [Nonempty ι] in
theorem test_actor (le : a+Cut.steps p ≤ t) (u : k<Cut.steps p)
    (hn : R.h i+n ≤ p+2) (w : C.test x a b k l i n z) :
    Terms (Cut.entry R.h (C.test x a b (k+1) l) (R.h i+n-1)) (C.cost b)
      ((acting ι).attach (R.X.row i) z) := by
  by_cases f : R.h i=0
  · rw [Paths.Left.row_zero R.X i f,map_zero,AddMonoidHom.zero_apply]
    exact Terms.empty
  have e := C.row i w.1 (by omega)
  have h : C.price (R.stage i) * 2^(p+2) ≤ C.cost b := by
    have := w.2.1
    exact (Nat.mul_le_mul_right _ (C.mono (by omega))).trans (Nat.le_add_left _ _)
  apply Terms.enlarge _ h
  apply e.map ((acting ι).atCoeff z)
  rintro _ ⟨j,m,y,eq,⟨v,c,ne,g⟩,rfl⟩
  rw [Paths.Left.atCoeff_single]
  have V := Set.union_subset_union c.included (Set.Subset.rfl (s:=assign x l))
  have p' := D.action (k:=a+k) (by omega) g w.2.2 V ne.2 (by omega)
  apply p'.change (singleAddHom j)
  intro y' hy
  exact ⟨j,m+n,y',by omega,⟨v,ne.2.trans (by have := w.2.1;omega),hy⟩,rfl⟩

omit [DecidableEq ι] [Nonempty ι] in
lemma test_down (le : a+Cut.steps p ≤ t) (u : k<Cut.steps p)
    (hn : n≤p+2) (w : C.test x a b k l i n z) :
    Terms (C.test x a b (k+1) l i (n-1)) (C.cost b) ((acting ι).d z) := by
  cases n with
  | zero =>
    rw [show (acting ι).d z = 0 from D.start_zero w.2.2];exact Terms.empty
  | succ n =>
    have f := D.down (by omega) w.2.2 (by omega)
    exact (f.enlarge (face_fee _ hn)).relax
      (fun _ a => ⟨w.1,w.2.1.trans (by omega),a⟩)

end Control
end HaefligerThurston.Localize
