import FourierSlotSlice
/-!
# Common physical tests on all direct readings of a fixed configuration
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

variable {σ : Localize.Label ι N} {s : I→ℝ} {K : I→Chart ι N b}
    {P Q : I→Palette ι (Set ι) (Fin (n+1))}


namespace Uniform
variable (H : Uniform σ K) (X : Reading W s A K P) (Y : Reading W s A K Q)

theorem compact_pair [Nonempty ι] (H : Uniform σ K)
    (X : Reading W s A K P) (Y : Reading W s A K Q)
    (i : ι) (v : ∀ᶠ j in cofinite,
      ∀ h, h≠∅ → Color.Equivalent (plots (P j) h) (plots (Q j) h)) :
    (pieces I σ).Relation (views i) H.track ∅ (H.cell X) (H.cell Y) := by
  apply operates H.marked (H.tail X) (H.tail Y) i H.track ∅
  filter_upwards [v] with j e
  rw [←H.zone]
  exact X.compact_pair Y j e

theorem compact_sum [Nonempty ι] (H : Uniform σ K)
    (X : Reading W s A K P) (Y : Reading W s A K Q)
    (i : ι) (v : ∀ᶠ j in cofinite,
      ∀ h, h≠∅ → Color.Equivalent (plots (P j) h) (plots (Q j) h)) :
    Placement.Linear.Model.gen (M:=(Model σ β).model) (H.cell X) -
    Placement.Linear.Model.gen (M:=(Model σ β).model) (H.cell Y) ∈
      ((pieces I σ).compactTest (views i) H.track β (defaultWidth I σ)).fit n := by
  apply ((pieces I σ).relative_iff (views i) H.track (room_bound I σ) (room_center i)).mpr
  exact ⟨∅,AddSubgroup.subset_closure ⟨_,_,H.compact_pair X Y i v,rfl⟩⟩

theorem test (H : Uniform σ K)
    (X : Reading W s A K P) (Y : Reading W s A K Q)
    (j : Base σ) (v : ∀ᶠ i in cofinite,
      ∀ h, j.val∉h → Color.Equivalent (plots (P i) h) (plots (Q i) h)) :
    Physical (X:=Model σ β)
      (ThinArray.exterior β (fun _ => ThinArray.Sheet.slab (Free (Base σ)) Trivial j 1))
      (H.cell X) (H.cell Y) := by
  apply sheet_selected H.marked (H.tail X) (H.tail Y)
  filter_upwards [v] with i e
  rw [←H.start i]
  exact X.strip_pair Y i j.val (by rw [H.axes];exact j.property) e

end Uniform

variable {p : ℕ}

theorem comparison (β : ThinArray.Weight I) (σ : Localize.Label ι N)
    (i : ι) (u : assignment I σ) (hp : 0<p)
    (low : Family.Low I (Free ({i}:Set ι)) p) (hn : n+1≤p) :
    Function.Bijective (((pieces I σ).includeCompact (views i) u β (defaultWidth I σ)).map (n+1)) :=
  (pieces I σ).smooth_comparison (views i) u β _ hp low hn

theorem selected_zero (β : ThinArray.Weight I) (σ : Localize.Label ι N)
    (i : ι) (u : assignment I σ) {J : Type} (f : J→Base σ) (j : J) (hp : 0<p)
    (low : Family.Low I (Free ({i}:Set ι)) p) (hn : n≤p) :
    Subsingleton (((pieces I σ).selectedTest (views i) u β (defaultWidth I σ) f).C.H n) :=
  (pieces I σ).smooth_selected (views i) u (room_bound I σ)
    (fun _ _ => le_rfl) β f j hp low hn

end Boxes

end HaefligerThurston.Fourier.Slot
