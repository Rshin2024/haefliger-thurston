import FullSlotPadding

/-!
# A canonical single-slot reading of genuine diagram chains

Use the actual compressed pasted map when it has an admissible smooth
extension. The fallback label only makes the operation total. All
claims about geometric input give a witness for the first branch.
-/

noncomputable section
namespace HaefligerThurston.Fourier.Slot.Develop
open Filter Real Smooth AffinePlot AffinePlot.Sheets
open scoped Classical Topology ContDiff RealInnerProductSpace
open Graph Graph.Color FreeAbelianGroup
open FiniteSlot (Valid)

variable {ι I : Type} [Fintype ι] {n m : ℕ}
  (a : ι → ℝ) (L : Space ι ≃L[ℝ] Space ι) {P : Sheets.Paint ι n}
  {u v : Point n → Equiv.Perm (Space ι)}

def value (P : Sheets.Paint ι n) (t : Point n) (z : Space ι) :=
  L (Sheet.paste a Sheet.color (plots P) t (L.symm z))

def Represents (P : Sheets.Paint ι n) (u : Point n → Equiv.Perm (Space ι)) :=
  Valid u ∧ ∀ t z, u t z = value a L P t z

lemma unique (h : Represents a L P u) (k : Represents a L P v) : u = v :=
  funext fun t => Equiv.ext fun z => (h.2 t z).trans (k.2 t z).symm

def decode (P : Sheets.Paint ι n) : FiniteSlot.Plot (Space ι) n :=
  if h : ∃ u, Represents a L P u then FiniteSlot.Plot.normalize _ h.choose_spec.1
    else FiniteSlot.Plot.base

lemma correct (h : Represents a L P u) :
    decode a L P = FiniteSlot.Plot.normalize u h.1 := by
  have hv : ∃ v, Represents a L P v := ⟨u,h⟩
  rw [decode,dite_eq_left hv]
  apply FiniteSlot.Plot.normalize_eq
  exact ⟨1,fun t => by rw [unique a L hv.choose_spec h,mul_one]⟩

lemma value_move (P : Sheets.Paint ι n) (r : Set ι → Actual ι) :
    value a L (P.move r) = value a L P := by
  have e (c) : normalizeAt (plots (P.move r) c) = normalizeAt (plots P c) :=
    (Color.equivalent_iff _ _).mpr ⟨r c,congrFun (Source.plot_move P r c)⟩
  funext t z
  simp only [value,Sheet.paste,Sheet.stitch,Sheet.localLift,e]

lemma move (P : Sheets.Paint ι n) (r : Set ι → Actual ι) :
    decode a L (P.move r) = decode a L P := by
  have e : Represents a L (P.move r) = Represents a L P := by
    unfold Represents
    rw [value_move]
  unfold decode
  simp only [e]

abbrev chains (ι : Type) [Fintype ι] := (FiniteSlot.model (Space ι)).A

def raw : FreeAbelianGroup (Color.Source ι (Set ι)) →+ chains ι :=
  lift (fun x => Placement.Linear.Model.gen (M:=FiniteSlot.model (Space ι)) (decode a L x.2))

def read : Sheets.Bundle ι →+ chains ι :=
  (_root_.HaefligerThurston.Vertical.project (FiniteSlot.model (Space ι))).comp
    ((raw a L).comp (Source.unpack ι _))

lemma raw_of (P : Sheets.Paint ι n) :
    raw a L (of ⟨n,P⟩) = Placement.Linear.Model.gen (M:=FiniteSlot.model (Space ι)) (decode a L P) :=
  lift_apply_of _ _

variable {N b : ℕ} {K : I → Slot.Chart ι N b} {β : ThinArray.Weight I}
  {W : ThinArray.Witness β} {d : I → ℝ} {A : ℕ → ℝ}
  {F : I → Sheets.Paint ι n}

lemma witness (x : Reading W d A K F) (i : I) :
    Represents (Color.first (K i).label) (zoom K W i) (F i) (expanded W x.source i) := by
  refine ⟨x.array.finite i,?_⟩
  intro t z
  rw [expanded,Function.comp_apply,push_apply,(x.source i).spec]
  rfl

theorem reading (x : Reading W d A K F) (i : I) :
    decode (Color.first (K i).label) (zoom K W i) (F i) = x.array.plot i :=
  correct _ _ (witness x i)

end HaefligerThurston.Fourier.Slot.Develop
