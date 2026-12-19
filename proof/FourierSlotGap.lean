import FourierSlotMark
/-!
# The exact support margin at the first cuts and at every additional cut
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
variable {N j : ℕ} {M : Localize.Markers ι N} {a : ι→ℝ} {R : Set ι}
    {σ : Localize.Label ι N} {L : Space ι ≃L[ℝ] Space ι}
    {g h : Palette ι (Set ι) (Fin (n+1))}
    {p : Wrapped a Sheet.color d A g} {q : Wrapped a Sheet.color d B h}
    {E : Set (Graph.Ω ι)} {z y : Space ι}


lemma equality (u : Color.Good E d C g) (w : Color.Good E d C h)
    (s : d*C 1≤1/4) {i : Set ι} (e : Equivalent (plots g i) (plots h i))
    (m : project z∈E) (t : Point n) : p.perm t z=q.perm t z := by
  rw [p.spec,q.spec,Sheet.paste,Sheet.paste,Sheet.stitch,Sheet.stitch,
    picked_eq u s m t _ i,picked_eq w s m t _ i,Sheet.localLift,Sheet.localLift,e]

omit [Fintype ι] in
lemma gap (e : k≤b) (u : project z∉Localize.protect M (Localize.tolerance N b) k)
    {i : ι × Cuts N} (v : i∈M) (t : ℤ) :
    band N/2 < |z i.1-Graph.center N i.2-t| := by
  by_contra! h
  apply u
  exact ⟨i,v,z i.1-t,circle_sub _ _,by rw [sub_right_comm];exact h.trans (Localize.margin_ge e)⟩

lemma less (l : ‖y-z‖ ≤ band N/8) (i : ι) :
    -(band N/8) ≤ y i-z i ∧ y i-z i ≤ band N/8 := by
  apply abs_le.mp
  rw [←Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (y-z) i).trans l

lemma inside (p : σ.Protected Set.univ) (e : k≤b)
    (u : project z∉Localize.protect σ.walls (Localize.tolerance N b) k)
    (c : Sheet.color (Sheet.index (first σ) z)=∅)
    (l : ‖y-z‖ ≤ band N/8) (s : Preserves L R) :
    Within σ.walls (first σ) R (L y) := by
  have w := (spaced N).pos
  constructor
  · intro i hi
    have h : Sheet.inside (first σ) i z :=
      by_contra (fun a => Set.notMem_empty i (c ▸ (show i∈Sheet.color (Sheet.index
        (first σ) z) from a)))
    have j := (Sheet.box _ _ _).mp h
    have r := gap e u (p i trivial) 0
    have t := gap e u (p i trivial) 1
    rw [Int.cast_zero,sub_zero] at r
    rw [Int.cast_one] at t
    change band N/2 < |z i-first σ i| at r
    change band N/2 < |z i-first σ i-1| at t
    rw [abs_of_nonneg (sub_nonneg.mpr j.1)] at r
    rw [abs_of_nonpos (by linarith [j.2] : z i-first σ i-1≤0)] at t
    rw [s.forward _ hi,Set.mem_Icc]
    constructor <;> linarith [less l i]
  intro i hi j t
  have h := gap e u hi t
  rw [s.forward _ j]
  have w := less l i.1
  have v := abs_le.mpr w
  exact le_trans (by linarith : band N/4≤|z i.1-Graph.center N i.2-t|-|y i.1-z i.1|)
    (by
      have a := abs_sub_abs_le_abs_sub (z i.1-Graph.center N i.2-t) (y i.1-Graph.center N i.2-t)
      rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,abs_sub_comm (z i.1) (y i.1)] at a
      linarith)

def beyond (a : ι→ℝ) (i : ι) (r : ℝ) :=
  {x : Space ι | x i≤a i-r ∨ a i+1+r≤x i}

omit [Fintype ι] in
lemma beyond_closed (a : ι→ℝ) (i : ι) (r : ℝ) : IsClosed (beyond a i r) := by
  rw [beyond,Set.ofPred_or]
  exact (isClosed_le (EuclideanSpace.proj i).continuous continuous_const).union
    (isClosed_le continuous_const (EuclideanSpace.proj i).continuous)

lemma outside (p : σ.Protected Set.univ) (e : k≤b)
    (u : project z∉Localize.protect σ.walls (Localize.tolerance N b) k)
    {i : ι} (c : ¬Sheet.inside (first σ) i z)
    (l : ‖y-z‖ ≤ band N/8) (s : Preserves L R) (hi : i∈R) :
    L y ∈ beyond (first σ) i (band N/4) := by
  have w := (spaced N).pos
  have r := gap e u (p i trivial) 0
  have t := gap e u (p i trivial) 1
  rw [Int.cast_zero,sub_zero] at r
  rw [Int.cast_one] at t
  change band N/2 < |z i-first σ i| at r
  change band N/2 < |z i-first σ i-1| at t
  rw [Sheet.box,Set.mem_Ico] at c
  rw [beyond,Set.mem_ofPred,s.forward _ hi]
  rcases lt_or_ge (z i) (first σ i) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h.le)] at r
    left;linarith [less l i]
  have v := le_of_not_gt (fun hv => c ⟨h,hv⟩)
  rw [abs_of_nonneg (by linarith : 0≤z i-first σ i-1)] at t
  right;linarith [less l i]


end HaefligerThurston.Fourier.Slot
