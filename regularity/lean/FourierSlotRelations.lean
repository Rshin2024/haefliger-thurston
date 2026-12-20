import FourierSlotObserved
/-!
# The exact compact and whole-sheet tests on the observed rectangular labels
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

open Graph Graph.Color
variable {N : ℕ} {M : Localize.Markers ι N} {R : Set ι} {a : ι→ℝ} {z : Space ι}

namespace Boxes

variable {i : ι} {c : Code M R}
open ThinArray.Slit

open ThinArray.Internal.Comparison (Trivial)
variable [DecidableEq ι] {I : Type} {u : Direction I R} {β : ThinArray.Weight I}
   {W : ThinArray.Witness β}

variable {σ : Localize.Label ι N} {F G : I→Point n→Equiv.Perm (Space ι)}
    {W' : ThinArray.Witness β}
variable (h : σ.Protected Set.univ) (X : Raw σ W F) (Y : Raw σ W' G)


def defaultWidth (I : Type) (σ : Localize.Label ι N) (_ : I) (_ : Base σ) := (1:ℝ)

omit [DecidableEq ι] in
lemma room_bound (I : Type) (σ : Localize.Label ι N) : (pieces I σ).Bounded :=
  data_bounded I _ _ _

lemma room_center (i : ι) :
    (pieces I σ).Centered (views i) := centered _ _ _

omit [DecidableEq ι] in
lemma coord_strip (σ : Localize.Label ι N) {z : Ports σ} {j : Base σ}
    (hz : z∈ThinArray.Sheet.slab (Free (Base σ)) Trivial j 1) :
    (frame σ).symm z∈stripAt (first σ) j.val := by
  have e := value (first σ) (Base σ) ((frame σ).symm z) j
  rw [←show frame σ=chart (first σ) (Base σ) from rfl,Equiv.apply_symm_apply] at e
  have q : |z.2.1 j|<1 := hz
  rw [e,coord,abs_lt] at q
  constructor <;> linarith [q.1,q.2]

lemma sheet_selected {j : Base σ}
    (e : ∀ᶠ t in cofinite, Outside (beyond (first σ) j.val (band N/4)) (F t) (G t)) :
    Physical (X:=Model σ β)
      (ThinArray.exterior β (fun _ => ThinArray.Sheet.slab (Free (Base σ)) Trivial j 1))
      (label h X) (label h Y) := by
  apply ((pieces I σ).whole_sheet (room_bound I σ)
    (L:=defaultWidth I σ) (fun _ _ => le_rfl) j (based h X) (based h Y)).mpr
  filter_upwards [e] with k v
  intro t z hz
  have p := included (coord_strip σ hz) (by
    exact div_pos (spaced N).pos (by norm_num) : 0<band N/4)
  exact congrArg (frame σ) (v.normalized _ _ _ p _)

abbrev assignment (I : Type) (σ : Localize.Label ι N) := Direction I (Base σ)

def source (W : ThinArray.Witness β) (σ : Localize.Label ι N) (u : assignment I σ) (t : I) :=
  tube σ.walls (first σ) (Base σ) (u.axis t) (W.val t)

lemma operates (i : ι) (u : assignment I σ) (s : Finset (assignment I σ))
    (e : ∀ᶠ t in cofinite, Outside (source W σ u t) (F t) (G t)) :
    (pieces I σ).Relation (views i) u s (label h X) (label h Y) := by
  refine ⟨_,_,based h X,based h Y,W,span (first σ) (Base σ),band N/4,
    (size_nonneg _).trans (covers_strip _ _),div_pos (spaced N).pos (by norm_num),?_⟩
  filter_upwards [e] with k v
  intro t z hz
  have a : (frame σ).symm z∉source W σ u k := by
    intro y
    have q := allowed u k i (M:=σ.walls) (W:=W) (Color.primary σ) s y
    rw [←show frame σ=chart (first σ) (Base σ) from rfl,Equiv.apply_symm_apply] at q
    exact hz q
  exact congrArg (frame σ) (v.normalized _ _ _ a _)

theorem difference (i : ι) (u : assignment I σ)
    (e : ∀ᶠ t in cofinite, Outside (source W σ u t) (F t) (G t)) :
    Placement.Linear.Model.gen (M:=(Model σ β).model) (label h X) -
    Placement.Linear.Model.gen (M:=(Model σ β).model) (label h Y) ∈
      ((pieces I σ).compactTest (views i) u β (defaultWidth I σ)).fit n := by
  apply ((pieces I σ).relative_iff (views i) u (room_bound I σ) (room_center i)).mpr
  exact ⟨∅,AddSubgroup.subset_closure ⟨_,_,operates h X Y i u ∅ e,rfl⟩⟩

end Boxes

end HaefligerThurston.Fourier.Slot
