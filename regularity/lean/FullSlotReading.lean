import FullSlotMaskMarks

/-!
# Masked agreement for the actual compressed Fourier readings
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Stage
open Filter Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Graph Graph.Color
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n m b : ℕ}
  {X : Stage ι I} {a : Weight I} {W : Witness a} {K : I → Slot.Chart ι X.N b}
  {s t : I → ℝ} {A B : ℕ → ℝ} {P Q : I → Palette ι (Set ι) (Fin (n+1))}
  (H : Boxes.Uniform X.tag K)

def read (X : Stage ι I) {K : I → Slot.Chart ι X.N b} (H : Boxes.Uniform X.tag K)
    (u : Reading W s A K P) : X.Entry a n where
  germ := H.cell u
  slot := u.array.plot
  rep := H.represents u
  allowed i x y e := H.periodic u i x y (Boxes.included e)

lemma read_pull (u : Reading W s A K P) (f : Fin (m+1) → Fin (n+1))
    (v : Reading W t B K (fun i => (P i).pull f)) :
    (X.modelOf a).pull (X.read H u) f = X.read H v :=
  FiniteSlot.Full.Entry.ext (u.faces v).2

lemma read_compact (u : Reading W s A K P) (v : Reading W s A K Q)
    (hv : ∀ i, (K i).axis.vector ∈ X.axes i) (S : Set I)
    (h : ∀ i ∈ S, ∀ c, c ≠ ∅ → Color.Equivalent (plots (P i) c) (plots (Q i) c)) :
    (X.full a).tests.compact.same (X.masked a S (X.read H u)) (X.masked a S (X.read H v)) := by
  let d : X.allowed := ⟨H.track,hv⟩
  apply compact_on (x:=X.read H u) (y:=X.read H v) (S:=S) d W (fun i hi => H.finite_compact u v i (h i hi))
  refine Eventually.of_forall ?_
  intro i hi q z hz
  have he := u.compact_pair v i (h i hi)
  rw [H.zone] at he
  exact he.normalized (u.array.finite i) (v.array.finite i) z hz q

lemma read_sheet (u : Reading W s A K P) (v : Reading W s A K Q)
    (j : X.selectedAxis) (S : Set I)
    (h : ∀ i ∈ S, ∀ c, j.val ∉ c → Color.Equivalent (plots (P i) c) (plots (Q i) c)) :
    ((X.full a).tests.sheet j).same (X.masked a S (X.read H u)) (X.masked a S (X.read H v)) := by
  apply sheet_on (x:=X.read H u) (y:=X.read H v) (S:=S) j (fun i hi => H.finite_strip u v i (X.point j) (h i hi))
  refine Eventually.of_forall ?_
  intro i hi q z hz
  have e := u.strip_pair v i j.val (by rw [H.axes];exact X.selected j.property) (h i hi)
  rw [H.start] at e
  exact e.normalized (u.array.finite i) (v.array.finite i) z (Slot.included hz (div_pos (spaced _).pos (by norm_num))) q

end HaefligerThurston.Fourier.Vertical.Stage
