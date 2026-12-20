import FullSlotPacketScreen
import FourierVerticalRetained

/-!
# Signed shuffle action on an individual vertical coordinate

The action sums all shuffles with their integral signs. Simplicial
naturality of execution gives the actual projection formula for any
raw representative of a shuffle.
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open ThinArray Slot Slot.Boxes Assembly
open Graph Graph.Color Paths
open Placement.Linear (draw draw_vector draw_empty draw_reindex by_words)
open Placement.Linear.Model (gen on_gen extend_gen simplex_vector)
open Refinement.Tuples

variable {ι I V : Type} [Fintype ι] [Nonempty ι] {n m r k : ℕ}
  {X Y : Stage ι I} {a : Weight I}

namespace Actor

abbrev Site (r n : ℕ) := Fin (r+1) × Fin (n+1)

variable (u : Actor a X Y r) (i : I) {x : FinPlot ι n} (h : Fits X x)

def drawPairs (h : Fits X x) : Raw (Site r n) →+ Slot.Develop.chains ι :=
  draw (fun _ v => gen (M:=Slot.Develop.localModel ι)
    (u.execute i h (corner ∘ (Prod.fst ∘ v)) (corner ∘ (Prod.snd ∘ v))))

lemma draw_vector (v : Fin (m+1) → Site r n) :
    u.drawPairs i h (word (List.ofFn v)) = gen (M:=Slot.Develop.localModel ι)
      (u.execute i h (corner ∘ (Prod.fst ∘ v)) (corner ∘ (Prod.snd ∘ v))) :=
  Placement.Linear.draw_vector _ _

lemma draw_cell (v : Fin (m+1) → Site r n) (z : Raw (Fin (m+1))) :
    u.drawPairs i h (reindex v z) =
      Placement.Linear.Model.simplex (M:=Slot.Develop.localModel ι)
        (u.execute i h (corner ∘ (Prod.fst ∘ v)) (corner ∘ (Prod.snd ∘ v))) z := by
  rw [drawPairs,draw_reindex,Placement.Linear.Model.simplex]
  congr 2
  funext l f
  apply congrArg (gen (M:=Slot.Develop.localModel ι))
  change _ = (u.execute _ _ _ _).pull (corner ∘ f)
  rw [u.execute_pull]
  simp only [Function.comp_def,bary_corner]

lemma draw_project (z : Raw (Site r n)) :
    _root_.HaefligerThurston.Vertical.project (Slot.Develop.localModel ι) (u.drawPairs i h z) =
    u.drawPairs i h (Diagram.Grid.raw _ (q _ z)) := by
  rw [Diagram.Grid.raw_q,map_sub,Diagram.Grid.removes_empty (u.drawPairs i h) (draw_empty _),
    sub_zero]
  apply by_words (f:=(_root_.HaefligerThurston.Vertical.project _).comp (u.drawPairs i h))
    (g:=(u.drawPairs i h).comp (Diagram.Grid.normalize _))
  · rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Diagram.Grid.on_word,Diagram.Grid.differences,
      drawPairs,draw_empty,map_zero]
  intro k v
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,u.draw_vector]
  have e : word (List.ofFn v) = reindex v (Stairs.ordered k) := by
    rw [Stairs.ordered,reindex_word,List.map_ofFn,Function.comp_id]
  rw [e,Stairs.ordered,reindex_word,← Diagram.Grid.maps,u.draw_cell]
  exact _root_.HaefligerThurston.Vertical.norm.gen_op _

lemma draw_restrict (f : Fin (m+1) → Fin (n+1)) (z : Raw (Site r m)) :
    u.drawPairs i (h.pull (corner ∘ f)) z =
    u.drawPairs i h (reindex (Prod.map id f) z) := by
  rw [drawPairs,drawPairs,draw_reindex]
  congr 2
  funext l v
  rw [u.execute_pull_left i h]
  simp only [Function.comp_def,bary_corner,Prod.map_fst,Prod.map_snd,id_eq]

def rawFollow : Slot.Develop.chains ι →+ Slot.Develop.chains ι :=
  Placement.Linear.Model.extend (M:=Slot.Develop.localModel ι) (fun n x =>
    if h : Fits X x then u.drawPairs i h (Refinement.Tuples.shuffle (Graph.whole r) (Graph.whole n))
    else 0)

def follow : Slot.Develop.chains ι →+ Slot.Develop.chains ι :=
  (_root_.HaefligerThurston.Vertical.project _).comp (u.rawFollow i)

lemma rawFollow_gen (h : Fits X x) :
    u.rawFollow i (gen (M:=Slot.Develop.localModel ι) x) =
      u.drawPairs i h (Refinement.Tuples.shuffle (Graph.whole r) (Graph.whole n)) := by
  rw [rawFollow,extend_gen,dite_eq_left h]

lemma rawFollow_word (z : Raw (Fin (n+1))) :
    u.rawFollow i (Placement.Linear.Model.simplex (M:=Slot.Develop.localModel ι) x z) =
    u.drawPairs i h (rightFactor (Graph.whole r) z) := by
  apply by_words (f:=(u.rawFollow i).comp (Placement.Linear.Model.simplex x))
    (g:=(u.drawPairs i h).comp (rightFactor (Graph.whole r)))
  · rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,rightFactor_word,shuffle_nil',
      Placement.Linear.Model.simplex,draw_empty,map_zero,map_zero]
  intro k v
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,rightFactor_word,simplex_vector,
    u.rawFollow_gen _ (h.pull (corner ∘ v)),u.draw_restrict i h,reindex_shuffle]
  simp only [Graph.whole,Diagram.whole,List.map_ofFn,Function.comp_id]

end Actor
end HaefligerThurston.Fourier.Vertical
