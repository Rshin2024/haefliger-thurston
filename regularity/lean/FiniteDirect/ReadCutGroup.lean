import FiniteDirect.Order
import FiniteDirect.ReadCutBasic

/-!
# Reading an arrow between live cuts

A compatible two-vertex evaluation on the cells of a fat realization
descends to the intersection of the two open cut domains.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.ReadCut
open scoped Topology unitInterval Classical
open Hur (S insert)
open Filter
variable {k : ℕ} {t : S k} {r s u : ℝ} {i j : IX k}
variable {D : Diagram} {Y : Type} [TopologicalSpace Y]

structure Pair (D : Diagram) (Y : Type) [TopologicalSpace Y] where
  outside : Y
  get : ∀ k, D.obj k → IX k → IX k → Y
  cont : ∀ k i j, Continuous (fun a => get k a i j)
  face : ∀ k p a i j, get (k+1) a (Fin.succAbove p i) (p.succAbove j) =
    get k (D.face k p a) i j

namespace Pair
variable (P : Pair D Y)

def read (r s : ℝ) (t : S k) (a : D.obj k) : Y :=
  if (∃ i, At t r i) ∧ (∃ j, At t s j) then
    P.get k a (pick t r) (pick t s) else P.outside

omit [FiniteDirect.Regularity] in
lemma read_eq (a : D.obj k) (h : At t r i) (g : At t s j) :
    P.read r s t a = P.get k a i j := by
  have hr : ∃ i, At t r i := ⟨i,h⟩
  have hs : ∃ j, At t s j := ⟨j,g⟩
  simp [read,hr,hs,pick_eq h,pick_eq g]

omit [FiniteDirect.Regularity] in
lemma read_insert (p : IX (k+1)) (a : D.obj (k+1)) :
    P.read r s (insert p t) a = P.read r s t (D.face k p a) := by
  by_cases hrs : (∃ i, At t r i) ∧ (∃ j, At t s j)
  · obtain ⟨⟨i,h⟩,j,g⟩ := hrs
    rw [P.read_eq a ((at_insert p).mpr h) ((at_insert p).mpr g),P.read_eq _ h g]
    exact P.face _ _ _ _ _
  · simp only [read,exists_insert,ite_eq_right hrs]

def eval (r s : ℝ) (z : D.Space) : Y :=
  Quot.lift (fun p : D.Pieces => P.read r s p.2.1 p.2.2)
    (by rintro _ _ e; cases e; exact P.read_insert _ _) z

omit [FiniteDirect.Regularity] in
lemma eval_cell (a : D.obj k) (h : At t r i) (g : At t s j) :
    P.eval r s (D.cell t a) = P.get k a i j := P.read_eq a h g

omit [FiniteDirect.Regularity] in
lemma continuous {z : D.Space} (hr : Live D r z) (hs : Live D s z) :
    ContinuousAt (P.eval r s) z := by
  apply continuousAt_cells ((isOpen_live D r).inter (isOpen_live D s)) _ ⟨hr,hs⟩
  rintro k p ⟨⟨i,h⟩,j,g⟩
  apply ((P.cont k i j).comp continuous_snd).continuousAt.congr_of_eventuallyEq
  have ho := ((at_open r i).inter (at_open s j)).preimage
    (continuous_fst (Y := D.obj k))
  filter_upwards [ho.mem_nhds (x := p) ⟨h,g⟩] with q hq
  exact P.eval_cell q.2 hq.1 hq.2

end Pair

variable {G : Type} [Group G] [TopologicalSpace G]

def groupPair (G : Type) [Group G] [TopologicalSpace G] : Pair (bar G) G where
  outside := 1
  get _ a := a.val
  cont _ i j := (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  face _ _ _ _ _ := rfl

def edge (G : Type) [Group G] [TopologicalSpace G] (r s : ℝ) (z : (bar G).Space) : G :=
  (groupPair G).eval r s z

omit [FiniteDirect.Regularity] in
lemma edge_cell (a : Lists G k) (h : At t r i) (g : At t s j) :
    edge G r s ((bar G).cell t a) = a.val i j := (groupPair G).eval_cell a h g

omit [FiniteDirect.Regularity] in
lemma edge_continuous {z : (bar G).Space} (hr : Live (bar G) r z) (hs : Live (bar G) s z) :
    ContinuousAt (edge G r s) z := (groupPair G).continuous hr hs

omit [FiniteDirect.Regularity] in
lemma edge_self {z : (bar G).Space} (hr : Live (bar G) r z) : edge G r r z = 1 := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨k,t,a⟩ := p
    obtain ⟨i,h⟩ := hr
    exact (edge_cell a h h).trans (a.property.identity i)

omit [FiniteDirect.Regularity] in
lemma edge_mul {z : (bar G).Space} (hr : Live (bar G) r z) (hs : Live (bar G) s z)
    (hu : Live (bar G) u z) : edge G r u z = edge G s u z * edge G r s z := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨k,t,a⟩ := p
    obtain ⟨i,h⟩ := hr
    obtain ⟨j,g⟩ := hs
    obtain ⟨l,f⟩ := hu
    exact (edge_cell a h f).trans ((a.property.product i j l).trans
      (congrArg₂ (· * ·) (edge_cell a g f).symm (edge_cell a h g).symm))

end FiniteOrderTools.FiniteGerms.ReadCut
