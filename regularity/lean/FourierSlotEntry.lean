import FourierSlotFull
/-!
# Concrete full slots of a uniform family of palette systems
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


variable [Nonempty ι] {O : Type}
namespace Uniform

def entry (H : Uniform σ K) (i : ι) (f : O→Base σ)
    (X : Reading W s A K P) : (full β σ i H.track f).Entry n where
  germ := H.cell X
  slot := X.array.plot
  rep := H.represents X
  allowed i x y e := H.periodic X i x y (included e)

theorem compact_entry (H : Uniform σ K) (i : ι) (f : O→Base σ)
    (X : Reading W s A K P) (Y : Reading W s A K Q)
    (h : ∀ j, ∀ c, c≠∅ → Color.Equivalent (plots (P j) c) (plots (Q j) c)) :
    (full β σ i H.track f).tests.compact.same (H.entry i f X) (H.entry i f Y) := by
  constructor
  · exact ⟨∅,((pieces I σ).relation_iff (views i) H.track (room_bound I σ)
      (room_center i) ∅ (H.cell X) (H.cell Y)).mpr
        (H.compact_pair X Y i (Eventually.of_forall h))⟩
  · exact fun j => H.finite_compact X Y _ (h j)

theorem sheet_entry (H : Uniform σ K) (i : ι) (f : O→Base σ) (o : O)
    (X : Reading W s A K P) (Y : Reading W s A K Q)
    (h : ∀ j, ∀ c, (f o).val∉c → Color.Equivalent (plots (P j) c) (plots (Q j) c)) :
    ((full β σ i H.track f).tests.sheet o).same (H.entry i f X) (H.entry i f Y) :=
  ⟨H.test X Y _ (Eventually.of_forall h),fun j => H.finite_strip X Y _ _ (h j)⟩

lemma pull (H : Uniform σ K) (i : ι) (f : O→Base σ)
    (X : Reading W s A K P) {l : I→ℝ} (v : Fin (m+1)→Fin (n+1))
    (Y : Reading W l B K (fun j => (P j).pull v)) :
    ((full β σ i H.track f).model.pull (H.entry i f X) v)=H.entry i f Y :=
  FiniteSlot.Full.Entry.ext (X.faces Y).2

end Uniform
end Boxes

end HaefligerThurston.Fourier.Slot
