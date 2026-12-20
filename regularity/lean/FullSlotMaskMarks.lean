import FullSlotStageNormalized

/-!
# Uniform geometric criteria on a part of the index set

Only the chosen part needs the prescribed compact comparison or
selected-sheet agreement. Outside it both columns are masked to the
constant plot. The permitted normal direction can depend on the pair.
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Stage
open Filter Set Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Graph Graph.Color
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ}
  (X : Stage ι I) (a : Weight I)

def masked (S : Set I) (x : X.Entry a n) := ((X.splicing a).mask S).f x

lemma masked_in {S : Set I} {i : I} (hi : i ∈ S) (x : X.Entry a n) :
    (X.masked a S x).slot i = x.slot i := (X.splicing a).inside hi _

lemma masked_out {S : Set I} {i : I} (hi : i ∉ S) (x : X.Entry a n) :
    (X.masked a S x).slot i = FiniteSlot.Plot.base := (X.splicing a).outside hi _

def reads (x : X.Entry a n) (i : I) (t : Point n) (z : Ports X.tag) :=
  observation X.tag ((x.slot i).val t) z

lemma reads_spec (x : X.Entry a n) :
    Represents (fun t => (x.germ.val t).val) (X.reads a x) := x.rep

omit [Nonempty ι] in
lemma tube_allowed (u : X.allowed) (w : Witness a) (i : I) {z : Space ι}
    (hz : z ∈ source w X.tag u.val i) :
    frame X.tag z ∈ X.cells.allowed X.coordinates u ∅ w (Slot.Boxes.span X.anchor X.reserved)
      (band X.N / 4) i := by
  have h := Boxes.allowed u.val i X.index (M:=X.tag.walls) (W:=w)
    (Color.primary X.tag) ∅ hz
  exact ⟨h.1,h.2.1,Or.inl (h.2.2.resolve_right (by simp))⟩

variable {X a} {x y : X.Entry a n} {S : Set I}

lemma compact_on (u : X.allowed) (w : Witness a)
    (h : ∀ i ∈ S, FiniteSlot.Marked X.room.total (x.slot i) (y.slot i))
    (k : ∀ᶠ i in cofinite, i ∈ S → ∀ t, ∀ z ∉ source w X.tag u.val i,
      (x.slot i).val t z = (y.slot i).val t z) :
    (X.full a).tests.compact.same (X.masked a S x) (X.masked a S y) := by
  constructor
  · rw [X.tail_direction a u]
    refine ⟨∅,((pieces I X.tag).relation_iff X.coordinates u (room_bound I X.tag)
      X.centered ∅ _ _).mpr ?_⟩
    let p := X.masked a S x
    let q := X.masked a S y
    refine ⟨_,_,X.reads_spec a p,X.reads_spec a q,w,Slot.Boxes.span X.anchor X.reserved,band X.N / 4,
      (size_nonneg _).trans (covers_strip _ _),div_pos (spaced _).pos (by norm_num),?_⟩
    filter_upwards [k] with i hi
    intro t z hz
    change observation X.tag ((X.masked a S x).slot i |>.val t) z =
      observation X.tag ((X.masked a S y).slot i |>.val t) z
    by_cases he : i ∈ S
    · rw [X.masked_in _ he,X.masked_in _ he]
      have e : (frame X.tag).symm z ∉ source w X.tag u.val i := by
        intro f
        have g := X.tube_allowed a u w i f
        rw [Equiv.apply_symm_apply] at g
        exact hz g
      exact congrArg (frame X.tag) (hi he t _ e)
    rw [X.masked_out _ he,X.masked_out _ he]
  intro i
  by_cases hi : i ∈ S
  · rw [X.masked_in _ hi,X.masked_in _ hi];exact h _ hi
  rw [X.masked_out _ hi,X.masked_out _ hi]
  exact (FiniteSlot.Marked.equiv _).refl _

lemma sheet_on (j : X.selectedAxis)
    (h : ∀ i ∈ S, FiniteSlot.Look (stripAt X.anchor j.val) (x.slot i) (y.slot i))
    (k : ∀ᶠ i in cofinite, i ∈ S → ∀ t, ∀ z ∈ stripAt X.anchor j.val,
      (x.slot i).val t z = (y.slot i).val t z) :
    ((X.full a).tests.sheet j).same (X.masked a S x) (X.masked a S y) := by
  constructor
  · let p := X.masked a S x
    let q := X.masked a S y
    apply (X.cells.whole_sheet (room_bound I X.tag) (L:=defaultWidth I X.tag)
      (fun _ _ => le_rfl) (X.point j) (X.reads_spec a p) (X.reads_spec a q)).mpr
    filter_upwards [k] with i hi
    intro t z hz
    change observation X.tag ((X.masked a S x).slot i |>.val t) z =
      observation X.tag ((X.masked a S y).slot i |>.val t) z
    by_cases he : i ∈ S
    · rw [X.masked_in _ he,X.masked_in _ he]
      exact congrArg (frame X.tag) (hi he t _ (coord_strip X.tag (j:=X.point j) hz))
    rw [X.masked_out _ he,X.masked_out _ he]
  intro i
  by_cases hi : i ∈ S
  · rw [X.masked_in _ hi,X.masked_in _ hi];exact h _ hi
  rw [X.masked_out _ hi,X.masked_out _ hi]
  exact (FiniteSlot.Look.equiv _).refl _

end HaefligerThurston.Fourier.Vertical.Stage
