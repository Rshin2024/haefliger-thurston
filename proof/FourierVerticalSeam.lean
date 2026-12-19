import FourierVerticalPlacement
/-!
# Physical seams and partial-period translations
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

variable {X Y Z : Stage ι I} {z x y : Space ι} {i j : ι}

open Graph

def hit (X : Stage ι I) (j : ι) (ρ : ℝ) (z : Space ι) :=
  ∃ k, (j,k)∈X.tag.walls ∧ project z∈collarAt j (Graph.center X.N k) ρ

namespace hit
lemma mono (h : hit X j ρ z) (e : ρ≤δ) : hit X j δ z := by
  obtain ⟨k,u,a⟩ := h
  exact ⟨k,u,Localize.collar_mono e a⟩

lemma change (h : hit X j ρ z) (Y : Stage ι I) : hit X j ρ (Sheet.change Y.anchor X.anchor z) := by
  obtain ⟨k,u,a⟩ := h
  refine ⟨k,u,?_⟩
  rw [Sheet.preserve]
  exact a

lemma left (h : hit Y j ρ z) (b : Link X Y) : hit X j ρ z := by
  obtain ⟨k,u,a⟩ := h
  obtain ⟨l,e,f⟩ := b.keep _ _ u
  exact ⟨l,e,by rw [f];exact a⟩

lemma first (a : Graph.collar (X.anchor j) ρ (circle (z j))) : hit X j ρ z :=
  ⟨_,X.covers j trivial,a⟩

lemma of_eq (h : hit X j ρ x) (e : circle (x j)=circle (y j)) : hit X j ρ y := by
  obtain ⟨k,u,a⟩ := h
  exact ⟨k,u,show collar _ _ (circle (y j)) from e ▸ (show collar _ _ (circle (x j)) from a)⟩

lemma move (h : hit X j ρ x) (e : |y j-x j|≤δ) : hit X j (ρ+δ) y := by
  obtain ⟨k,u,t,a,v⟩ := h
  refine ⟨k,u,t+(y j-x j),?_,?_⟩
  · change ((t:ℝ):UnitAddCircle)=((x j:ℝ):UnitAddCircle) at a
    change ((t+(y j-x j):ℝ):UnitAddCircle)=((y j:ℝ):UnitAddCircle)
    rw [AddCircle.coe_add,a,←AddCircle.coe_add,add_sub_cancel]
  · rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add v e)

lemma near (h : hit X j ρ x) (e : ‖y-x‖≤δ) : hit X j (ρ+δ) y :=
  h.move (by rw [←Real.norm_eq_abs];exact (PiLp.norm_apply_le (y-x) _).trans e)

end hit

def jump (X Y : Stage ι I) (z : Space ι) (j : ι) : ℤ :=
  Sheet.index Y.anchor z j-Sheet.index X.anchor z j

lemma jump_zero (h : Link X Y) (t : j∉X.reserved) (z : Space ι) : jump X Y z j=0 := by
  rw [jump,Sheet.index,Sheet.index,h.fixed _ t,sub_self]

lemma jump_cross (h : Link X Y) (e : jump X Y x j≠jump X Y y j)
    (b : |y j-x j|≤ρ) : hit X j ρ y := by
  by_cases u : Sheet.index X.anchor x j=Sheet.index X.anchor y j
  · have v : Sheet.index Y.anchor x j≠Sheet.index Y.anchor y j := fun v =>
      e (congrArg₂ (·-·) v u)
    exact (hit.first (X:=Y) (j:=j) (z:=y) (Sheet.near_coordinate v b)).left h
  exact hit.first (Sheet.near_coordinate u b)

def along (j : ι) (k : ℤ) : Space ι :=
  edge Set.univ ⟨j,trivial⟩ k

omit [Fintype ι] in
lemma along_same (j : ι) (l : ℤ) : along j l j=(l:ℝ) := by simp [along,Slot.Boxes.edge]

omit [Fintype ι] in
lemma along_ne (h : i≠j) (l : ℤ) : along j l i=0 := by simp [along,Slot.Boxes.edge,h]

omit [Fintype ι] in
lemma along_zero (j : ι) : along j 0=0 := by ext i;simp [along,Slot.Boxes.edge]

lemma along_lattice (j : ι) (l : ℤ) : along j l∈Lattice (standard ι) :=
  to_deck Set.univ ⟨j,trivial⟩ l

lemma along_project (j : ι) (l : ℤ) (z : Space ι) : project (z+along j l)=project z := by
  rw [add_comm]
  exact project_deck ⟨_,along_lattice _ _⟩ _

lemma hit.along_add (h : hit X j ρ z) (i : ι) (l : ℤ) : hit X j ρ (z+along i l) := by
  obtain ⟨k,u,a⟩ := h
  exact ⟨k,u,by rw [along_project];exact a⟩

lemma hit.line (h : hit X j X.gap z) (t : j∈X.reserved) (l : ℤ) :
    Slot.Boxes.line X.tag z (z+along j l) := ⟨⟨j,t⟩,l,rfl,h⟩

def Deckwise (X : Stage ι I) (ρ : ℝ) (f : Space ι→Space ι) :=
  ∀ j∈X.reserved, ∀ z, hit X j ρ z → ∀ l, f (z+along j l)=f z

lemma Deckwise.mono {f : Space ι→Space ι} (h : Deckwise X ρ f) (e : δ≤ρ) :
    Deckwise X δ f := fun _ t _ w => h _ t _ (w.mono e)


end HaefligerThurston.Fourier.Vertical
