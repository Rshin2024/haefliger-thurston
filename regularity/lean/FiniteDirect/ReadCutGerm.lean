import FiniteDirect.Order
import FiniteDirect.ReadCutGroup

/-!
# The tautological germ cocycle on the open cover by cuts
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.ReadCut
open scoped Topology unitInterval
open Hur (S)
variable {k : ℕ} {t : S k} {r s u : ℝ} {i j : IX k}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def objPair (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Pair (gamma E) E where
  outside := 0
  get _ a i _ := a.val.1 i
  cont _ i _ := (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)
  face _ _ _ _ _ := rfl

def germPair (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Pair (gamma E) (Arrow E) where
  outside := unit 0
  get _ a := a.val.2
  cont _ i j := (continuous_apply j).comp
    ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))
  face _ _ _ _ _ := rfl

def obj (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ)
    (z : (gamma E).Space) : E := (objPair E).eval r r z

def arrow (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (r s : ℝ)
    (z : (gamma E).Space) : Arrow E := (germPair E).eval r s z

variable {z : (gamma E).Space}

lemma obj_cell (a : Strings E k) (h : At t r i) :
    obj E r ((gamma E).cell t a) = a.val.1 i := (objPair E).eval_cell a h h

lemma arrow_cell (a : Strings E k) (h : At t r i) (g : At t s j) :
    arrow E r s ((gamma E).cell t a) = a.val.2 i j := (germPair E).eval_cell a h g

lemma obj_continuous (hr : Live (gamma E) r z) : ContinuousAt (obj E r) z :=
  (objPair E).continuous hr hr

lemma arrow_continuous (hr : Live (gamma E) r z) (hs : Live (gamma E) s z) :
    ContinuousAt (arrow E r s) z := (germPair E).continuous hr hs

lemma src_arrow (hr : Live (gamma E) r z) (hs : Live (gamma E) s z) :
    src (arrow E r s z) = obj E r z := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨k,t,a⟩ := p
    obtain ⟨i,h⟩ := hr
    obtain ⟨j,g⟩ := hs
    exact (congrArg src (arrow_cell a h g)).trans
      ((a.property.source i j).trans (obj_cell a h).symm)

lemma tgt_arrow (hr : Live (gamma E) r z) (hs : Live (gamma E) s z) :
    tgt (arrow E r s z) = obj E s z := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨k,t,a⟩ := p
    obtain ⟨i,h⟩ := hr
    obtain ⟨j,g⟩ := hs
    exact (congrArg tgt (arrow_cell a h g)).trans
      ((a.property.target i j).trans (obj_cell a g).symm)

lemma arrow_self (hr : Live (gamma E) r z) : arrow E r r z = unit (obj E r z) := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨k,t,a⟩ := p
    obtain ⟨i,h⟩ := hr
    exact (arrow_cell a h h).trans
      ((a.property.identity i).trans (congrArg unit (obj_cell a h).symm))

lemma arrow_product (hr : Live (gamma E) r z) (hs : Live (gamma E) s z)
    (hu : Live (gamma E) u z) :
    RepresentsProduct (arrow E r s z) (arrow E s u z) (arrow E r u z) := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨k,t,a⟩ := p
    obtain ⟨i,h⟩ := hr
    obtain ⟨j,g⟩ := hs
    obtain ⟨l,f⟩ := hu
    change RepresentsProduct (arrow E r s ((gamma E).cell t a))
      (arrow E s u ((gamma E).cell t a)) (arrow E r u ((gamma E).cell t a))
    rw [arrow_cell a h g,arrow_cell a g f,arrow_cell a h f]
    exact a.property.product i j l

lemma live_normal (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (z : (gamma E).Space) :
    Live (bar (FiniteGerms.GL E)) r ((normal E).realize z) ↔ Live (gamma E) r z := by
  induction z using Quot.ind with | mk p => exact Iff.rfl

lemma derivative_arrow (hr : Live (gamma E) r z) (hs : Live (gamma E) s z) :
    derivative (arrow E r s z) =
    edge (FiniteGerms.GL E) r s ((normal E).realize z) := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨k,t,a⟩ := p
    obtain ⟨i,h⟩ := hr
    obtain ⟨j,g⟩ := hs
    exact (congrArg derivative (arrow_cell a h g)).trans
      (edge_cell (normalSimplex E k a) h g).symm

end FiniteOrderTools.FiniteGerms.ReadCut
