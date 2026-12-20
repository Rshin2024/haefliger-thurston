import FullSlotPasteTests

/-!
# Splicing actual vertical entries on arbitrary sets of slots
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Stage
open Filter Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Placement.Linear (ordinary)
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n p : ℕ}
  (X : Stage ι I) (a : Weight I)

lemma last_observation (x : X.Entry a n) (i : I) (z : Ports X.tag) :
    observation X.tag ((x.slot i).val (last n)) z = z := by
  rw [(x.slot i).based]
  exact (frame X.tag).apply_symm_apply z

def paste (S : Set I) (x y : X.Entry a n) : X.Entry a n where
  germ := FiniteSlot.Paste.plot S x.germ y.germ
  slot := ThinArray.splice S x.slot y.slot
  rep := by
    let f := fun (x : X.Entry a n) i t z => observation X.tag ((x.slot i).val t) z
    have he := FiniteSlot.Paste.splice_reads S (x:=x.germ) (y:=y.germ) (f:=f x) (g:=f y)
      x.rep y.rep (Eventually.of_forall (X.last_observation a x))
      (Eventually.of_forall (X.last_observation a y))
    intro t
    apply (he t).congr
    refine Eventually.of_forall ?_
    intro i z
    change splice S (f x) (f y) i (t i) z = observation X.tag ((splice S x.slot y.slot i).val (t i)) z
    by_cases hi : i ∈ S
    · rw [splice_mem hi,splice_mem hi]
    rw [splice_out hi,splice_out hi]
  allowed := by
    intro i
    by_cases h : i ∈ S
    · rw [splice_mem h];exact x.allowed i
    rw [splice_out h];exact y.allowed i

def splicing : FiniteSlot.Splicing (X.full a) where
  mix := X.paste a
  left h _ _ := splice_mem h _ _
  right h _ _ := splice_out h _ _

lemma respects_compact : (X.splicing a).Respects (X.full a).tests.compact := by
  intro S n x y u v h k
  refine ⟨FiniteSlot.Paste.layers (X.cells.layers X.coordinates X.chosen a) h.1 k.1 S,?_⟩
  intro i
  by_cases hi : i ∈ S
  · rw [(X.splicing a).left hi,(X.splicing a).left hi];exact h.2 _
  rw [(X.splicing a).right hi,(X.splicing a).right hi];exact k.2 _

lemma respects_sheet (j : X.selectedAxis) :
    (X.splicing a).Respects ((X.full a).tests.sheet j) := by
  intro S n x y u v h k
  refine ⟨FiniteSlot.Paste.outer _ h.1 k.1 S,?_⟩
  intro i
  by_cases hi : i ∈ S
  · rw [(X.splicing a).left hi,(X.splicing a).left hi];exact h.2 _
  rw [(X.splicing a).right hi,(X.splicing a).right hi];exact k.2 _

lemma respects_direction (d : X.allowed) :
    (X.splicing a).Respects (X.directionTest a d) := by
  intro S n x y u v h k
  refine ⟨FiniteSlot.Paste.physical ((X.cells.layers X.coordinates d a).patch ∅) h.1 k.1 S,?_⟩
  intro i
  by_cases hi : i ∈ S
  · rw [(X.splicing a).left hi,(X.splicing a).left hi];exact h.2 _
  rw [(X.splicing a).right hi,(X.splicing a).right hi];exact k.2 _

end HaefligerThurston.Fourier.Vertical.Stage
