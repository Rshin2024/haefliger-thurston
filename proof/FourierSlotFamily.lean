import FourierSlotSettings
/-!
# Uniform construction of the finite and tail readings at a prescribed compression witness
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


structure Size (W : Witness a) (N : ℕ) (A : ℕ→ℝ) (s : I→ℝ) (ι : Type) [Fintype ι] : Prop where
  nn : ∀ r,0≤A r
  nonneg : ∀ i,0≤s i
  allowed : ∀ i,s i≤allowance ι N A
  rapid : Assembly.Rates.Rapid W.val s

def tests (K : I→Chart ι N b) (i : I) :=
  reserved (K i).label.walls ((K i).label.reserved:Set ι)

def zoom (K : I→Chart ι N b) (W : Witness a) (i : I) :=
  (K i).axis.change (-W.val i)

def expanded (W : Witness a) (X : ∀ i, (K i).Actual (s i) A (P i)) (i : I) :=
  push (zoom K W i) ∘ (X i).perm

structure Reading (W : Witness a) (s : I→ℝ) (A : ℕ→ℝ) (K : I→Chart ι N b)
    (P : I→Palette ι (Set ι) (Fin (n+1))) where
  valid : ∀ i, (K i).Mem (s i) A (P i)
  size : Size W N A s ι
  source : ∀ i, (K i).Actual (s i) A (P i)
  array : Array W (tests K) (expanded W source)
  seams : ∀ i z y, (z,y)∈tests K i →
    FiniteSlot.Align (array.plot i).val (array.plot i).val z (z+y)

lemma Size.low (v : Size W N A s ι) (i : I) : s i*A 1≤band N/8 :=
  (permits v.nn (v.nonneg i) (v.allowed i)).1

lemma Size.fit (v : Size W N A s ι) (i : I) : s i*price ι N A 1≤1/2 :=
  (permits v.nn (v.nonneg i) (v.allowed i)).2

theorem reading [Nonempty ι] (h : ∀ i, (K i).Mem (s i) A (P i)) (e : Size W N A s ι) :
    Nonempty (Reading W s A K P) := by
  let X := fun i => Classical.choice (Chart.realize (h i) e.nn (e.nonneg i) (e.allowed i))
  obtain ⟨u,v,_⟩ := compressed (Y:=X) (b:=b) (A:=A)
    (M:=fun i => (K i).label.walls) (K:=fun i => (K i).step)
    (l:=zoom K W) (v:=fun i => ((K i).label.reserved:Set ι))
    h (fun i => (K i).depth) e.low e.rapid e.nonneg (price_nn _ _ _) e.fit
    (fun i => (K i).axis.protects (K i).line _)
    (Axis.direct (fun i => (K i).axis) W.nonneg W)
    (Axis.reverse (fun i => (K i).axis) (fun _ => le_rfl))
  exact ⟨h,e,X,u,v⟩

namespace Reading
variable (x : Reading W s A K P) (y : Reading W s A K Q)

def zone (K : I→Chart ι N b) (W : Witness a) (i : I) :=
  tube (K i).label.walls (first (K i).label) ((K i).label.reserved:Set ι) (K i).axis (W.val i)

lemma compact_pair [Nonempty ι] (i : I)
    (v : ∀ h, h≠∅ → Color.Equivalent (plots (P i) h) (plots (Q i) h)) :
    Outside (zone K W i) (expanded W x.source i) (expanded W y.source i) :=
  distinguished (P:=x.source i) (Q:=y.source i) (x.valid i) (y.valid i) (x.size.low i)
    (K i).depth (K i).cuts v (K i).line (W.nonneg i)

lemma strip_pair (i : I) (j : ι) (r : j∈(K i).label.reserved)
    (v : ∀ h, j∉h → Color.Equivalent (plots (P i) h) (plots (Q i) h)) :
    Outside (beyond (first (K i).label) j (band N/4))
      (expanded W x.source i) (expanded W y.source i) :=
  Slot.strip (P:=x.source i) (Q:=y.source i) (x.valid i) (y.valid i) (x.size.low i)
    (K i).depth (K i).cuts r ((K i).axis.protects (K i).line _) v

end Reading

end HaefligerThurston.Fourier.Slot
