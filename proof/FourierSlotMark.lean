import FourierSlotTransport
import FiniteSlotMarks
/-!
# Normalized finite-slot agreement from a common bound on every transported disagreement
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

variable {K U : Set (Space ι)}

def Outside (K : Set (Space ι)) (x y : Point n→Equiv.Perm (Space ι)) :=
  ∀ z t, x t z ≠ y t z → ∀ s, x s z∈K

namespace Outside

omit [Fintype ι] in
lemma monotone (a : Outside K x y) (e : K⊆U) : Outside U x y :=
  fun _ _ h _ => e (a _ _ h _)

omit [Fintype ι] in
lemma same (h : Outside K x y) (z : Space ι) (e : z∉K) (s t : Point n) :
    x s ((x t).symm z)=y s ((y t).symm z) := by
  have a (u) : x u ((x t).symm z)=y u ((x t).symm z) := by
    by_contra v
    exact e (by simpa using h _ _ v t)
  have b : (y t).symm z=(x t).symm z :=
    (y t).symm_apply_eq.mpr (by rw [←a,Equiv.apply_symm_apply])
  rw [b,a]

lemma normalized (h : Outside K x y) (u : FiniteSlot.Valid x) (v : FiniteSlot.Valid y)
    (z : Space ι) (e : z∉K) (s : Point n) :
    (FiniteSlot.Plot.normalize x u).val s z=(FiniteSlot.Plot.normalize y v).val s z :=
  h.same _ e _ _

lemma alignment (h : Outside K x y) (u : FiniteSlot.Valid x) (v : FiniteSlot.Valid y)
    {z : Space ι} (e : Kᶜ∈𝓝 z) :
    FiniteSlot.Align (FiniteSlot.Plot.normalize x u).val (FiniteSlot.Plot.normalize y v).val z z := by
  have a : FiniteSlot.Same Kᶜ x y := fun p hp => h.same p hp
  exact (a.align e).shift _ _

lemma marked (h : Outside K x y) (u : FiniteSlot.Valid x) (v : FiniteSlot.Valid y)
    (k : IsCompact K) (e : K⊆U) :
    FiniteSlot.Marked U (FiniteSlot.Plot.normalize x u) (FiniteSlot.Plot.normalize y v) :=
  ⟨K,k,e,fun _ g => h.alignment u v (k.isClosed.isOpen_compl.mem_nhds g)⟩

end Outside

variable {N : ℕ} {M : Localize.Markers ι N} {a : ι→ℝ} {R : Set ι}
open Graph

def Within (M : Localize.Markers ι N) (a : ι→ℝ) (R : Set ι) (x : Space ι) :=
  (∀ i∈R, x i∈Set.Icc (a i+band N/4) (a i+1-band N/4)) ∧
    ∀ j∈M, j.1∈R → ∀ k : ℤ, band N/4 ≤ |x j.1-Graph.center N j.2-k|

def size (ι : Type) [Fintype ι] : ℝ := 3*((Fintype.card ι:ℝ)+1)

def tube (M : Localize.Markers ι N) (a : ι→ℝ) (R : Set ι) (v : Axis ι) (t : ℝ) :=
  {x : Space ι | ‖x‖≤size ι ∧ |⟪v.vector,x⟫| ≤ exp (-t)*size ι ∧ Within M a R x}

omit [Fintype ι] in
lemma closed : IsClosed {x | Within M a R x} := by
  simp only [Within,Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_Icc.preimage (EuclideanSpace.proj i).continuous) ?_
  refine isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun k => ?_
  exact isClosed_le continuous_const
    ((((EuclideanSpace.proj j.1).continuous.sub continuous_const).sub continuous_const).abs)

lemma compact (M : Localize.Markers ι N) (a : ι→ℝ) (R : Set ι) (v : Axis ι) (t : ℝ) :
    IsCompact (tube M a R v t) := by
  apply (isCompact_closedBall (0:Space ι) (size ι)).of_isClosed_subset
  · simp only [tube,Set.ofPred_and]
    exact (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le (innerSL ℝ v.vector).continuous.abs continuous_const).inter closed)
  exact fun _ h => mem_closedBall_zero_iff.mpr h.1


end HaefligerThurston.Fourier.Slot
