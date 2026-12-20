import FullSlotPacketShuffle

/-!
# Agreement between the genuine diagonal action and the compressed signed shuffle
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open ThinArray Slot Slot.Boxes Assembly
open Graph Graph.Color Paths
open Placement.Linear (draw draw_empty by_words)
open Placement.Linear.Model (gen on_gen extend_gen simplex_vector)
open Refinement.Tuples

variable {ι I V : Type} [Fintype ι] [Nonempty ι] {n m r k N b : ℕ}
  {X Y : Stage ι I} {a : Weight I} (u : Actor a X Y r) (i : I)

namespace Actor

lemma follow_project {x : FinPlot ι n} (h : Fits X x) :
    u.follow i (_root_.HaefligerThurston.Vertical.project (Slot.Develop.localModel ι)
      (gen (M:=Slot.Develop.localModel ι) x)) =
      u.drawPairs i h (Diagram.Grid.raw _ (Color.shuffle r n)) := by
  rw [follow,AddMonoidHom.comp_apply,_root_.HaefligerThurston.Vertical.project,
    _root_.HaefligerThurston.Vertical.norm.gen_op,u.rawFollow_word i h]
  change _root_.HaefligerThurston.Vertical.project _ (u.drawPairs i h
    (rightFactor (Graph.whole r) (Diagram.Grid.normalize _ (Stairs.ordered n)))) = _
  rw [u.draw_project,← rawPair_word,← pair_q,Stairs.ordered,Diagram.Grid.indistinguishable]
  rfl

lemma follow_gen {x : FinPlot ι n} (h : Fits X x) :
    u.follow i (gen (M:=Slot.Develop.localModel ι) x) =
      u.drawPairs i h (Diagram.Grid.raw _ (Color.shuffle r n)) := by
  rw [follow,AddMonoidHom.comp_apply,u.rawFollow_gen i h,u.draw_project,← pair_simplex]
  rfl

end Actor

namespace View

variable [DecidableEq ι] {K : I → Slot.Chart ι N b} (H : View X K)
  {W : Witness a} {C : Spectral.Compression W K}
  {d : I → ℝ} {A : ℕ → ℝ} {P : I → Sheets.Paint ι n} (x : Spectral.Reading C d A P)
  {M : Graph.Model ι (Fin (r+1))} {g : Point r → Lifts ι} {R : Space ι ≃L[ℝ] Space ι}
  (hh : ∀ t, (torus ι).ρ (g t) = Graph.sample M id t)
  (l : ∀ t, torusGauge (g t) 1 ≤ Graph.band N/8)
  (f : ∀ t z, u.g i t z = R (action (g t) ((C.map i).symm z)))

include H in
lemma permitted : Fits X (x.array.plot i) := (H.entry x).allowed i

include hh l f

lemma raw_join (z : Raw (Actor.Site r n)) :
    Slot.Develop.raw Y.anchor R (Source.view (Color.join M (P i)) z) =
    u.drawPairs i (permitted i H x) z := by
  apply by_words (f:=(Slot.Develop.raw Y.anchor R).comp (Source.view (Color.join M (P i))))
  · rw [AddMonoidHom.comp_apply,Source.view_word,
      show Source.atom (Diagram.label (Color.join M (P i)) []) = 0 from rfl,map_zero,
      Actor.drawPairs,draw_empty]
  intro k v
  rw [AddMonoidHom.comp_apply,Source.view_word,Diagram.vector,Source.atom,Slot.Develop.raw_of,
    Source.center,Slot.Develop.move,H.execute x u i v hh l f]
  exact (u.draw_vector i (permitted i H x) v).symm

theorem read_join (z : Normal (Actor.Site r n)) :
    Slot.Develop.read Y.anchor R (Diagram.trace
      ((Diagram.Grid.inclusion (base ι (Set ι))).send (Color.join M (P i))) z) =
      u.drawPairs i (permitted i H x) (Diagram.Grid.raw _ z) := by
  rw [Slot.Develop.read,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Source.unpack_trace,
    raw_join u i H x hh l f]
  erw [u.draw_project i (permitted i H x),Diagram.Grid.restored]

include H x in
theorem compatible :
    Slot.Develop.read Y.anchor R
      ((Diagram.diagonal (Graph.act ι) (Set ι)).left.act (Color.draw M) (Color.realize (P i))) =
      u.follow i (Slot.Develop.read X.anchor (C.map i) (Color.realize (P i))) := by
  rw [Color.pushed,read_join u i H x hh l f,Slot.Develop.read_realize (H.eligible x i),H.decoded x i,
    u.follow_project i (permitted i H x)]

end View
end HaefligerThurston.Fourier.Vertical
