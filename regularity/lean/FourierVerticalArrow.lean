import FourierVerticalStage
/-!
# The data of a changing chart and a smooth bounded actor
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

variable {X Y Z : Stage ι I}

/-- A permitted inclusion with a change of sheet. Each retained cut in physical
coordinates is an old cut. Releases are allowed before a new linear scale is applied. -/
structure Link (X Y : Stage ι I) : Prop where
  axes : ∀ i, X.axes i ≤ Y.axes i
  flags : Y.flags ⊆ X.flags
  reserve : Y.reserved ⊆ X.reserved
  fixed : ∀ j∉X.reserved, Y.anchor j=X.anchor j
  keep : ∀ j k, (j,k)∈Y.tag.walls → ∃ l, (j,l)∈X.tag.walls ∧
    Graph.center X.N l=Graph.center Y.N k
  gap : Y.gap≤X.gap

namespace Link
lemma refl (X : Stage ι I) : Link X X :=
  ⟨fun _ => le_rfl,Set.Subset.rfl,Set.Subset.rfl,fun _ _ => rfl,
    fun _ k h => ⟨k,h,rfl⟩,le_rfl⟩

lemma trans (h : Link X Y) (k : Link Y Z) : Link X Z where
  axes i := (h.axes i).trans (k.axes i)
  flags := k.flags.trans h.flags
  reserve := k.reserve.trans h.reserve
  fixed j e := (k.fixed j (fun t => e (h.reserve t))).trans (h.fixed j e)
  keep j l e := by
    obtain ⟨l',u,v⟩ := k.keep j l e
    obtain ⟨l'',s,t⟩ := h.keep j l' u
    exact ⟨_,s,t.trans v⟩
  gap := k.gap.trans h.gap

def flag (h : Link X Y) (j : Y.selectedAxis) : X.selectedAxis := ⟨j.val,h.flags j.property⟩

end Link

abbrev Map (ι I : Type) [Fintype ι] (r : ℕ) := I→Point r→Equiv.Perm (Space ι)
abbrev Ratio (ι I : Type) [Fintype ι] := I→Space ι≃L[ℝ]Space ι

def relative (g : Map ι I r) (i : I) (t : Point r) :=
  g i t * (g i (AffinePlot.last r))⁻¹

def offsetAt (L : Ratio ι I) (g : Map ι I r) (i : I) (z : Space ι) :=
  g i (AffinePlot.last r) z-L i z

def inverseAt (L : Ratio ι I) (g : Map ι I r) (i : I) (z : Space ι) :=
  (g i (AffinePlot.last r)).symm z-(L i).symm z

def Uniform (u : I→Space ι→Space ι) :=
  (∀ i, ContDiff ℝ ∞ (u i)) ∧ ∀ n, ∃ C, ∀ i, Rapid.Size (u i) n C

/-- Only the based variation needs to be rapid. The background acts by a uniform
change of coordinates, even at finite exceptional slots. -/
structure Regular (a : Weight I) (L : Ratio ι I) (g : Map ι I r) : Prop where
  direct : Uniform (offsetAt L g)
  reverse : Uniform (inverseAt L g)
  bounded : ∃ C, ∀ i, ‖(L i).toContinuousLinearMap‖≤C ∧
    ‖(L i).symm.toContinuousLinearMap‖≤C
  valid : ∀ i, FiniteSlot.Valid (relative g i)
  rapid : ∃ w : Witness a, Extension w (fun i t z => relative g i t z-z)

/-- A geometric operation applied separately to every slot. The deck change
from X.anchor to Y.anchor is applied before the maps g. -/
structure Actor (a : Weight I) (X Y : Stage ι I) (r : ℕ) where
  link : Link X Y
  g : Map ι I r
  L : Ratio ι I
  regular : Regular a L g
  preserves : ∀ i, Preserves (L i) Y.reserved
  deck : ∀ i t z v, v∈Lattice (standard ι) → (∀ j∉Y.reserved, v j=0) →
    g i t (z+v)=g i t z+v
  margin : ∀ i t z j, j∈Y.reserved → |g i t z j-z j|≤X.gap-Y.gap
  scalar : ∀ i, ∃ d : ℝ, 0<d ∧ ∀ v∈X.axes i, L i v=d•v ∧
    ∀ z, ⟪v,L i z⟫=d*⟪v,z⟫
  passive : ∀ i t z v, v∈X.axes i → g i t (z+v)=g i t z+L i v
  narrow : ∃ w : Witness a, ∃ C : ℝ, ∀ i t z v, v∈X.axes i →
    |⟪v,g i t z-L i z⟫|≤C*exp (-w.val i)*‖v‖


end HaefligerThurston.Fourier.Vertical
