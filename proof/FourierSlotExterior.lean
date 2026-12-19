import FourierSlotException
/-!
# An exterior germ fixes a neighborhood of the entire closed selected slot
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

variable {σ : Localize.Label ι N}
    {F G : I→FiniteSlot.Plot (Space ι) n}
    {X Y : (Model σ β).Plot n}



open ThinArray.Sheet (slab step step_apply step_dist coord_dist)

lemma distant {z : Ports σ} {j : Base σ} (p : 0<δ) (q : δ≤1)
    (h : ∀ y∈slab (Free (Base σ)) Trivial j 1, δ≤dist z y) :
    1+δ/2≤|z.2.1 j| := by
  by_cases u : |z.2.1 j|<1
  · have a := h z u
    rw [dist_self] at a
    exact (p.not_ge a).elim
  have v (t : ℝ) (ht : |t|<1) : δ≤|t-z.2.1 j| := by
    have a := h (z+step _ _ j (t-z.2.1 j)) (by
      change |(z+step _ _ j _).2.1 j|<1
      rw [step_apply,add_sub_cancel];exact ht)
    rwa [step_dist] at a
  rcases le_or_gt 0 (z.2.1 j) with e|e
  · rw [abs_of_nonneg e] at u ⊢
    have a := v (1-δ/2) (by rw [abs_lt];constructor <;> linarith)
    rw [abs_of_nonpos (by linarith)] at a;linarith
  · rw [abs_of_nonpos e.le] at u ⊢
    have a := v (-1+δ/2) (by rw [abs_lt];constructor <;> linarith)
    rw [abs_of_nonneg (by linarith)] at a;linarith

omit [DecidableEq ι] in
lemma far_coord {x y : Space ι} {j : Base σ}
    (g : 1+δ/2≤|(frame σ x).2.1 j|) (w : dist (frame σ y) (frame σ x)≤δ/4) :
    y∈beyond (first σ) j.val (δ/8) := by
  have hw := (coord_dist _ _ j).trans w
  have t := abs_sub_abs_le_abs_sub ((frame σ x).2.1 j) ((frame σ y).2.1 j)
  rw [abs_sub_comm ((frame σ x).2.1 j)] at t
  have f : 1+δ/4≤|(frame σ y).2.1 j| := by linarith
  rw [frame,value,coord] at f
  rcases le_or_gt (2*(y j.val-first σ j.val)-1) 0 with a|a
  · rw [abs_of_nonpos a] at f;left;linarith
  · rw [abs_of_nonneg a.le] at f;right;linarith

lemma selected_mark (p : represent X F) (q : represent Y G) {j : Base σ}
    (e : Physical (X:=Model σ β)
      (ThinArray.exterior β (fun _ => slab (Free (Base σ)) Trivial j 1)) X Y) :
    ∀ᶠ i in cofinite, FiniteSlot.Look (stripAt (first σ) j.val) (F i) (G i) := by
  obtain ⟨w,r,hr,t⟩ := compare p q e
  have h : 0<exp (-r) := exp_pos _
  filter_upwards [t,distance_small p (by positivity : 0<exp (-r)/4)] with i a b
  have u : Outside (beyond (first σ) j.val (exp (-r)/8)) (F i).val (G i).val :=
    fun z t e v => far_coord (distant h (exp_le_one_iff.mpr (neg_nonpos.mpr hr))
      (a t z e)) (b v z)
  have g := strip_look _ (F i).valid (G i).valid (by positivity) u
  rwa [FiniteSlot.Plot.normalized,FiniteSlot.Plot.normalized] at g

end Boxes

end HaefligerThurston.Fourier.Slot
