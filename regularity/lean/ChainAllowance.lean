import ChainActTest

/-! Verification of every hypothesis of the quantitative cut
contraction on the actual uncolored vertical group. -/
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


omit [DecidableEq ι] in
lemma test_rise (le : a+Cut.steps p ≤ t) (u : k<Cut.steps p)
    (hn : n≤p+1) (w : C.test x a b k l i n z) :
    Terms (C.test x a b (k+1) l i (n+1)) (C.cost b)
      ((Gate.division (p:=p) x).H z) :=
  ((D.prism (by omega) x w.2.2 hn).enlarge (track_fee _ hn)).relax
    (fun _ e => ⟨w.1,w.2.1.trans (by omega),e⟩)

omit [DecidableEq ι] in
lemma test_cut (le : a+Cut.steps p ≤ t) (u : k<Cut.steps p)
    (y : Cuts p) (hn : n≤p+1) (w : C.test x a b k l i n z) :
    Terms (C.test x a b (k+1) (y::l) i n) (C.cost b)
      ((Gate.division (p:=p) x).S y z) :=
  ((D.insert (by omega) x y l w.2.2 hn).enlarge (slice_fee _ hn)).relax
    (fun _ e => ⟨w.1,w.2.1.trans (by omega),e⟩)

def allowance (x : ι) (b : ℕ) (le : a+Cut.steps p ≤ t) :
    Cut.Budget R.X (Gate.division (p:=p) x) p (Cut.steps p) (C.cost b) where
  Q := C.test x a b
  mono u _ _ _ _ _ h := C.test_mono u h
  less w f := C.test_delete w f
  down u _ _ _ _ hn w := C.test_down le u hn w
  zero _ _ _ _ w := D.start_zero w.2.2
  actor u _ _ _ _ hn w := C.test_actor le u hn w
  rise u _ _ _ _ hn w := C.test_rise le u hn w
  cut u c _ _ _ _ hn w := C.test_cut le u c hn w

end Control
end HaefligerThurston.Localize
