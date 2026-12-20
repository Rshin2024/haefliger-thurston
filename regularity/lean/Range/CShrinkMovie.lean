import Range.MY
import Range.CSupport
import FiniteDirect.Fold
import Mathlib.Tactic.Group

/-!
# A simultaneous left action on a marked simplex

The common time-dependent left factor cancels when two plots are
compared at one parameter. Normalization therefore changes every
active set by the same fixed permutation at the first vertex.
-/

noncomputable section
namespace HTRange.C.Shrink
open FiniteTransport Critical.Component Critical.Shift Equiv Metric
open FiniteOrderTools Strip
open scoped unitInterval

variable {n r k m : ℕ} {M : Marks}

private def height (b : V k → Bool) : Δ k → I :=
  Box.Fold.clock (fun j => (j, b j))

private theorem height_cont (b : V k → Bool) : Continuous (height b) := by
  apply Continuous.subtype_mk
  exact (continuous_apply 0).comp (continuous_subtype_val.comp
    (stdSimplex.continuous_map (Box.Fold.bit (fun j => (j, b j)))))

private theorem height_pull (b : V k → Bool) (u : V m → V k) (s : Δ m) :
    height b (stdSimplex.map u s) = height (b ∘ u) s :=
  Box.Fold.clock_comp (fun j => (j, b j)) u s

private theorem height_off (s : Δ k) : height (fun _ => false) s = 0 :=
  Box.Fold.clock_false s

private theorem height_on (s : Δ k) : height (fun _ => true) s = 1 :=
  Box.Fold.clock_true s

def moveX (a : Paths (E n) r) (x : XObj n r Set.univ k) (b : V k → Bool) :
    XObj n r Set.univ k := by
  have H := ((family a).precomp (height_cont b)).mul x.val.regular
  refine ⟨Plot.normalize _ H, ?_⟩
  obtain ⟨R,hR⟩ := H.support
  exact ⟨_,isCompact_closedBall _ _,Set.subset_univ _,fun s => (hR s).mul (hR _).inv⟩

private theorem moveX_val (a : Paths (E n) r) (x : XObj n r Set.univ k)
    (b : V k → Bool) (s : Δ k) :
    (moveX a x b).val.val s =
      a.val (height b s) * x.val.val s * (a.val (height b (origin k)))⁻¹ := by
  change _ * (a.val _ * x.val.val (origin k))⁻¹ = _
  rw [x.val.start, mul_one]
  rfl

private theorem moveX_pull (a : Paths (E n) r) (x : XObj n r Set.univ k)
    (b : V k → Bool) (u : V m → V k) :
    moveX a (x.pull u) (b ∘ u) = (moveX a x b).pull u := by
  apply XObj.ext
  intro s
  change (moveX a (x.pull u) (b ∘ u)).val.val s =
    (moveX a x b).val.val (stdSimplex.map u s) *
    ((moveX a x b).val.val (stdSimplex.map u (origin m)))⁻¹
  rw [moveX_val, moveX_val, moveX_val, height_pull, height_pull]
  simp only [XObj.pull, Plot.pull, Plot.normalize, Function.comp_apply]
  group

private theorem active_move (a : Paths (E n) r) (x : YObj n r M Set.univ k)
    (b : V k → Bool) (i : M.B) {y : E n}
    (hy : y ∈ moved (moveX a x.base b) (fun l => moveX a (x.entry i l) b)) :
    (a.val (height b (origin k)))⁻¹ y ∈ x.active i := by
  obtain ⟨l, s, h⟩ := hy
  refine ⟨l, s, ?_⟩
  intro e
  apply h
  simp only [moveX_val, Perm.mul_apply, e]

def moveY (a : Paths (E n) r) (x : YObj n r M Set.univ k) (b : V k → Bool) :
    YObj n r M Set.univ k where
  base := moveX a x.base b
  entry i l := moveX a (x.entry i l) b
  disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro y hi hj
    exact Set.disjoint_left.mp (x.disjoint hij) (active_move a x b i hi)
      (active_move a x b j hj)

def panels (a : Paths (E n) r) (M : Marks) :
    Strip.Map ((strip (Y n r M Set.univ)).prod (Strip.Obj.tuples Bool))
      (strip (Y n r M Set.univ)) where
  app x := moveY a x.1 x.2
  natural u x := YObj.ext (moveX_pull a x.1.base x.2 u)
    (fun i l => moveX_pull a (x.1.entry i l) x.2 u)

def movie (a : Paths (E n) r) (M : Marks) :
    Movie (strip (Y n r M Set.univ)) (strip (Y n r M Set.univ)) :=
  Movie.ofMap (panels a M)

private theorem moveX_start (a : Paths (E n) r) (x : XObj n r Set.univ k) :
    moveX a x (fun _ => false) = x := by
  apply XObj.ext
  intro s
  rw [moveX_val, height_off, height_off, Critical.Component.start, inv_one, one_mul, mul_one]

theorem movie_start (a : Paths (E n) r) (x : YObj n r M Set.univ k) :
    (movie a M).endpoint false x = x := by
  refine (Movie.endpoint_ofMap (panels a M) x false).trans ?_
  exact YObj.ext (moveX_start a x.base) (fun i l => moveX_start a (x.entry i l))

theorem moveX_end (a : Paths (E n) r) (x : XObj n r Set.univ k) (s : Δ k) :
    (moveX a x (fun _ => true)).val.val s = a.val 1 * x.val.val s * (a.val 1)⁻¹ := by
  rw [moveX_val, height_on, height_on]

end HTRange.C.Shrink
