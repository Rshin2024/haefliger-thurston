import Range.CMovieX
import Range.MY

/-! Straightening all entries of a marked tuple preserves disjointness. -/

noncomputable section
namespace HTRange.C

open FiniteTransport FiniteOrderTools Strip Equiv
open FiniteTransport.Box.Fold (Mark constant)

variable {n r k m j : ℕ} {M : Marks} {x : YObj n r M Set.univ k}

theorem movieAllTiny_pull (hx : AllTiny x) (w : V j → V k) : AllTiny (x.pull w) :=
  ⟨movieTiny_pull hx.1 w, fun i l => movieTiny_pull (hx.2 i l) w⟩

/-- The inverse of the new base vertex takes every changed point
back into the original active set of the same mark. -/
private theorem movieLift_moved (hr : 2 ≤ r) (hx : AllTiny x)
    (v : Mark m k) (i : M.B) {a : E n}
    (ha : a ∈ moved (movieLift hr hx.1 v) (fun l => movieLift hr (hx.2 i l) v)) :
    (x.base.val.val (stdSimplex.vertex (v 0).1)).symm a ∈ x.active i := by
  obtain ⟨l,t,ht⟩ := ha
  let u : Δ k := stdSimplex.vertex (v 0).1
  let p := x.base.val.val u
  let q := (x.entry i l).val.val u
  by_contra h
  have he (s : Δ k) :
      (x.entry i l).val.val s (p.symm a) = x.base.val.val s (p.symm a) := by
    by_contra hn
    exact h ⟨l,s,hn⟩
  have hq : q.symm a = p.symm a :=
    q.injective ((q.apply_symm_apply a).trans ((he u).trans (p.apply_symm_apply a)).symm)
  apply ht
  rw [movieLift_apply, movieLift_apply]
  change convex hr (hx.2 i l) (movieParam v t) (q.symm a) =
    convex hr hx.1 (movieParam v t) (p.symm a)
  rw [hq]
  exact convex_congr_apply hr (hx.2 i l) hx.1 he _

/-- The common prism parameter is used by the base and by every entry. -/
def movieTuple (hr : 2 ≤ r) (hx : AllTiny x) (v : Mark m k) :
    YObj n r M Set.univ m where
  base := movieLift hr hx.1 v
  entry i l := movieLift hr (hx.2 i l) v
  disjoint := by
    intro i i' hii
    apply Set.disjoint_left.mpr
    intro a ha ha'
    exact Set.disjoint_left.mp (x.disjoint hii)
      (movieLift_moved hr hx v i ha) (movieLift_moved hr hx v i' ha')

theorem movieTuple_pull (hr : 2 ≤ r) (hx : AllTiny x) (v : Mark m k) (w : V j → V m) :
    (movieTuple hr hx v).pull w = movieTuple hr hx (v ∘ w) :=
  YObj.ext (movieLift_pull hr hx.1 v w) fun i l => movieLift_pull hr (hx.2 i l) v w

theorem movieTuple_side (hr : 2 ≤ r) {y : YObj n r M Set.univ (k+1)} (hy : AllTiny y)
    (i : Fin (k+2)) (v : Mark m k) :
    movieTuple hr (movieAllTiny_pull hy i.succAbove) v =
      movieTuple hr hy (sideMap i ∘ v) :=
  YObj.ext (movieLift_side hr hy.1 i v) fun a l => movieLift_side hr (hy.2 a l) i v

open scoped Classical in
private def runY (hr : 2 ≤ r) (x : YObj n r M Set.univ k) (v : Mark m k) :
    YObj n r M Set.univ m :=
  if hx : AllTiny x then movieTuple hr hx v else yBase n r M Set.univ m

private theorem runY_eq (hr : 2 ≤ r) (hx : AllTiny x) (v : Mark m k) :
    runY hr x v = movieTuple hr hx v := by
  rw [runY, dite_eq_left hx]

def movieY (n r : ℕ) (M : Marks) (hr : 2 ≤ r) :
    Movie (strip (Y n r M Set.univ)) (strip (Y n r M Set.univ)) where
  ok x := AllTiny x
  run x v := runY hr x v
  face {k m x} hx i v := by
    change (runY hr x v).pull i.succAbove = runY hr x (v ∘ i.succAbove)
    rw [runY_eq hr hx, runY_eq hr hx]
    exact movieTuple_pull hr hx v i.succAbove
  side {k m x} hx i v := by
    change runY hr (YObj.pull x i.succAbove) v = runY hr x (sideMap i ∘ v)
    rw [runY_eq hr (movieAllTiny_pull hx _), runY_eq hr hx]
    exact movieTuple_side hr hx i v

theorem movieY_run (hr : 2 ≤ r) (hx : AllTiny x) (v : Mark m k) :
    (movieY n r M hr).run x v = movieTuple hr hx v :=
  runY_eq hr hx v

theorem movieY_run_base (hr : 2 ≤ r) (hx : AllTiny x) (v : Mark m k) :
    ((movieY n r M hr).run x v).base = (movieX n r hr).run x.base v := by
  rw [movieY_run hr hx, movieX_run hr hx.1]
  rfl

theorem movieY_run_entry (hr : 2 ≤ r) (hx : AllTiny x) (v : Mark m k)
    (i : M.B) (l : Fin (M.len i)) :
    ((movieY n r M hr).run x v).entry i l = (movieX n r hr).run (x.entry i l) v := by
  rw [movieY_run hr hx, movieX_run hr (hx.2 i l)]
  rfl

theorem movieY_false (hr : 2 ≤ r) (hx : AllTiny x) :
    (movieY n r M hr).endpoint false x = x := by
  apply YObj.ext
  · exact (movieY_run_base hr hx (constant k false)).trans (movieX_false hr hx.1)
  · intro i l
    exact (movieY_run_entry hr hx (constant k false) i l).trans (movieX_false hr (hx.2 i l))

theorem movieY_true_base (hr : 2 ≤ r) (hx : AllTiny x) :
    ((movieY n r M hr).endpoint true x).base = (movieX n r hr).endpoint true x.base :=
  movieY_run_base hr hx (constant k true)

theorem movieY_true_entry (hr : 2 ≤ r) (hx : AllTiny x) (i : M.B) (l : Fin (M.len i)) :
    ((movieY n r M hr).endpoint true x).entry i l =
      (movieX n r hr).endpoint true (x.entry i l) :=
  movieY_run_entry hr hx (constant k true) i l

end HTRange.C
