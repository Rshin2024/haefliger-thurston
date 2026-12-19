import FourierSlotEquations
/-!
# The compact equation and all integral spectator rows admit a common finite stage
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

namespace Rect
open ThinArray ThinArray.Slit
open Placement.Linear (Model)
open ThinArray.Sheet (E slab)

variable {I D J P K Q H O W : Type} [Fintype J] [DecidableEq J] [Fintype K]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {n p : ℕ} (R : Cells I K J)
  (B : H → Coordinates I (E D J P) (ℝ × Q)) (j : H)
  (a : Weight I) (L : I→J→ℝ) (f : O→J)


variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {w : Weight I} {X : Medium w F} {G : Type} [Group G]
    {x y : X.Plot n} {φ : X.val→*G}


open FiniteSlot (Col)
variable [FiniteDimensional ℝ F] {T : Layers w F H}

lemma compact_iff {z : X.model.A} :
    z∈(compact T X).ker n ↔ z∈(T.relative X).union.fit n := by
  constructor
  · intro h
    apply (AddSubgroup.closure_le _).mpr _ h
    rintro _ ⟨x,y,⟨s,e⟩,rfl⟩
    exact (T.relative_iff X).mpr ⟨s,AddSubgroup.subset_closure ⟨x,y,e,rfl⟩⟩
  · intro h
    obtain ⟨s,e⟩ := (T.relative_iff X).mp h
    exact FiniteSlot.pair_mono (M:=X.model) (R:=Physical (T.patch s).area)
      (S:=(compact T X).same) (fun _ _ h => ⟨s,h⟩) e

omit [FiniteDimensional ℝ F] in
lemma sheet_iff {S : I→Set F} {z : X.model.A} :
    z∈(sheet X S).ker n ↔ z∈X.model.grade n ∧ (sheetMap X S).linear z=0 :=
  pairs_iff _ (exterior_iff S)

lemma common [Finite W] {z : Col W X.model}
    (h : ∀ i, z i∈(compact T X).ker n) :
    ∃ s, ∀ i, z i∈((T.relative X).stage s).fit n := by
  let _ : Fintype W := Fintype.ofFinite W
  choose s hs using (fun i : W =>
    ((T.relative X).union_mem).mp (compact_iff.mp (h (FreeAbelianGroup.of i))))
  let S := Finset.univ.biUnion s
  refine ⟨S,FiniteSlot.on_columns (M:=X.model) (fun i => ?_)⟩
  have e : s i ⊆ S := fun k hk =>
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hk⟩
  exact (T.relative X).mono e n (hs i)

def all (T : Layers w F H) (X : Medium w F) (S : O→I→Set F) :
    FiniteSlot.Equations (action X) O where
  compact := compact T X
  sheet j := sheet X (S j)

lemma fit_iff {S : O→I→Set F} {H' : O→AddSubgroup (FreeAbelianGroup W)}
    {z : Col W X.model} :
    z∈(all T X S).fit H' n ↔ (∀ i, z i∈(T.relative X).union.fit n) ∧
      (∀ j, ∀ i∈H' j, (sheetMap X (S j)).linear (z i)=0) := by
  rw [FiniteSlot.Equations.mem]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨fun _ => compact_iff.mp (h _),fun _ _ t => (sheet_iff.mp (k _ _ t)).2⟩
  · rintro ⟨h,k⟩
    exact ⟨fun _ => compact_iff.mpr (h _),fun j i t =>
      sheet_iff.mpr ⟨(T.relative X).union.small _ (h _),k j i t⟩⟩

lemma selected_iff {S : O→I→Set F} {H' : O→AddSubgroup (FreeAbelianGroup W)}
    (h : ∀j,H' j=⊤) {z : Col W X.model} :
    z∈(all T X S).fit H' n ↔ ∀ i, z i∈(T.selected X S).union.fit n := by
  rw [FiniteSlot.Equations.mem]
  constructor
  · rintro ⟨a,b⟩ i
    exact (T.selected_iff X S).mpr ⟨compact_iff.mp (a i),fun j =>
      b j i (by rw [h];trivial)⟩
  · intro t
    exact ⟨fun i => compact_iff.mpr ((T.selected_iff X S).mp (t i)).1,fun j i _ =>
      ((T.selected_iff X S).mp (t i)).2 j⟩

end Rect

end HaefligerThurston.Fourier.Slot
