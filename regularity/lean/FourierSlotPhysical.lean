import FourierSlotFamily
/-!
# Every common exterior and every selected sheet give the actual two relative tests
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
open ThinArray ThinArray.Slit
variable {I : Type} {N : ℕ} {K : I→Chart ι N b}
    {a : Weight I} {W : Witness a} {s : I→ℝ}
    {P Q : I→Palette ι (Set ι) (Fin (n+1))}


namespace Reading
variable (x : Reading W s A K P) (y : Reading W s A K Q)

lemma finite_compact [Nonempty ι] (i : I) {U : Set (Space ι)}
    (e : zone K W i ⊆ U)
    (v : ∀ h, h≠∅ → Color.Equivalent (plots (P i) h) (plots (Q i) h)) :
    FiniteSlot.Marked U (x.array.plot i) (y.array.plot i) :=
  (x.compact_pair y i v).marked (x.array.finite i) (y.array.finite i)
    (Slot.compact ..) e

lemma finite_strip (i : I) (j : ι) (r : j∈(K i).label.reserved)
    (v : ∀ h, j∉h → Color.Equivalent (plots (P i) h) (plots (Q i) h)) :
    FiniteSlot.Look (stripAt (first (K i).label) j) (x.array.plot i) (y.array.plot i) :=
  strip_look _ (x.array.finite i) (y.array.finite i)
    (div_pos (spaced _).pos (by norm_num)) (x.strip_pair y i j r v)

theorem tail_compact [Nonempty ι] {U : Region a (Space ι)} {V : Witness a}
    (r : ℝ) (h : 0≤r) (e : ∀ᶠ i in cofinite, zone K W i ⊆ U.zone V r i)
    (v : ∀ᶠ i in cofinite, ∀ h, h≠∅ → Color.Equivalent (plots (P i) h) (plots (Q i) h)) :
    Physical (X:=seamed a (tests K)) U x.array.label y.array.label :=
  x.array.physical y.array h (v.mono (fun _ p => x.compact_pair y _ p)) e

theorem tail_strip (j : I→ι) (r : ∀ᶠ i in cofinite, j i∈(K i).label.reserved)
    (v : ∀ᶠ i in cofinite, ∀ h, j i∉h → Color.Equivalent (plots (P i) h) (plots (Q i) h)) :
    Physical (X:=seamed a (tests K))
      (exterior a (fun i => stripAt (first (K i).label) (j i))) x.array.label y.array.label :=
  x.array.strip y.array (div_pos (spaced N).pos (by norm_num : (0:ℝ)<4))
    ((r.and v).mono (fun i p => x.strip_pair y i _ p.1 p.2))

end Reading

end HaefligerThurston.Fourier.Slot
