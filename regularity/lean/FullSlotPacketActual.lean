import FullSlotPacketView

/-!
# Spectrally compressed representatives and their marked tests
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.View
open Filter Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Graph Graph.Color Paths

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n m N b : ℕ}
  {X : Stage ι I} {K : I → Slot.Chart ι N b} (H : View X K)
  {a : Weight I} {W : Witness a} {C : Spectral.Compression W K}
  {s l : I → ℝ} {A B : ℕ → ℝ} {P Q : I → Sheets.Paint ι n}

lemma pull (x : Spectral.Reading C s A P) (f : Fin (m+1) → Fin (n+1))
    (y : Spectral.Reading C l B (fun i => (P i).pull f)) :
    (X.modelOf a).pull (H.entry x) f = H.entry y :=
  FiniteSlot.Full.Entry.ext (x.faces y).2

omit [DecidableEq ι] [Nonempty ι] in
lemma witness (x : Spectral.Reading C s A P) (i : I) :
    Slot.Develop.Represents (Color.first (K i).label) (C.map i) (P i)
      (Spectral.expanded C x.source i) := by
  refine ⟨x.array.finite i,?_⟩
  intro t z
  rw [Spectral.expanded,Function.comp_apply,push_apply,(x.source i).spec]
  rfl

include H in
omit [DecidableEq ι] [Nonempty ι] in
lemma eligible (x : Spectral.Reading C s A P) (i : I) :
    Slot.Develop.Eligible X.anchor (C.map i) (P i) := by
  have h := x.size.low i
  rw [← H.start i]
  refine ⟨⟨_,witness x i⟩,_,_,_,_,x.valid i,Color.covers (K i).cuts (K i).depth,?_,?_⟩
  · linarith [(spaced N).small]
  linarith [(spaced N).pos]

include H in
omit [DecidableEq ι] [Nonempty ι] in
lemma decoded (x : Spectral.Reading C s A P) (i : I) :
    Slot.Develop.decode X.anchor (C.map i) (P i) = x.array.plot i := by
  rw [← H.start i]
  exact Slot.Develop.correct _ _ (witness x i)

omit [DecidableEq ι] [Nonempty ι] in
lemma motion_bound (x : Spectral.Reading C s A P) (i : I) (t : Point n) (z : Space ι) :
    ‖Spectral.expanded C x.source i t z - z‖ ≤ band N / 4 := by
  have h := x.size.low i
  have he := Slot.near (U:=x.source i) (x.valid i)
    (by linarith [(spaced N).small]) t ((C.map i).symm z)
  rw [Spectral.expanded,Function.comp_apply,Slot.displace]
  apply ((C.map i).toContinuousLinearMap.le_opNorm _).trans
  exact (mul_le_of_le_one_left (norm_nonneg _) (C.direct i)).trans
    (he.trans (by linarith [(spaced N).pos]))

lemma read_compact (x : Spectral.Reading C s A P) (y : Spectral.Reading C s A Q)
    (S : Set I) (h : ∀ i ∈ S, ∀ c, c ≠ ∅ → Color.Equivalent (plots (P i) c) (plots (Q i) c)) :
    (X.full a).tests.compact.same (X.masked a S (H.entry x)) (X.masked a S (H.entry y)) := by
  apply Stage.compact_on (x:=H.entry x) (y:=H.entry y) (S:=S) H.direction W
  · exact fun i hi => x.finite_compact y i ((H.zone W i).trans
      (tube_covered (Color.primary X.tag) _ _)) (h i hi)
  refine Eventually.of_forall ?_
  intro i hi t z hz
  exact (x.compact_pair y i (h i hi)).normalized (x.array.finite i) (y.array.finite i)
    z (fun e => hz (H.zone W i e)) t

lemma read_sheet (x : Spectral.Reading C s A P) (y : Spectral.Reading C s A Q)
    (j : X.selectedAxis) (S : Set I)
    (h : ∀ i ∈ S, ∀ c, j.val ∉ c → Color.Equivalent (plots (P i) c) (plots (Q i) c)) :
    ((X.full a).tests.sheet j).same (X.masked a S (H.entry x)) (X.masked a S (H.entry y)) := by
  have hj (i) : j.val ∈ (K i).label.reserved := by
    change j.val ∈ ((K i).label.reserved:Set ι)
    rw [H.reserve]
    exact X.selected j.property
  apply Stage.sheet_on (x:=H.entry x) (y:=H.entry y) (S:=S) j
  · intro i hi
    rw [← H.start i]
    exact x.finite_strip y i j.val (hj i) (h i hi)
  refine Eventually.of_forall ?_
  intro i hi t z hz
  have e := x.strip_pair y i j.val (hj i) (h i hi)
  rw [H.start] at e
  exact e.normalized (x.array.finite i) (y.array.finite i) z
    (Slot.included hz (div_pos (spaced N).pos (by norm_num))) t

end HaefligerThurston.Fourier.Vertical.View
