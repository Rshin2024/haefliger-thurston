import PathsOutputGeometry

/-!
# Physical readings for full multi-axis frames

The same family of compressed permutations gives both the individual
plots and the tail array. Only a common block contraction and
preservation of the reserved coordinates are needed here.
-/

noncomputable section
namespace HaefligerThurston.Paths.Spectral
open Filter Real Fourier Fourier.Slot Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open Graph Graph.Color ThinArray.Slit ThinArray.Slit.Analysis
open scoped Classical Topology ContDiff RealInnerProductSpace

variable {ι I : Type} [Fintype ι] {n b N : ℕ}
  {A : ℕ → ℝ} {K : I → Fourier.Slot.Chart ι N b}
  {a : ThinArray.Weight I} {W : ThinArray.Witness a} {s : I → ℝ}
  {P Q : I → Palette ι (Set ι) (Fin (n+1))}

structure Compression (W : ThinArray.Witness a) (K : I → Fourier.Slot.Chart ι N b) where
  map : I → Space ι ≃L[ℝ] Space ι
  preserves : ∀ i, Preserves (map i) ((K i).label.reserved:Set ι)
  direct : ∀ i, ‖(map i).toContinuousLinearMap‖ ≤ 1
  inverse : Rapid.Moderate W.val (fun i => ‖(map i).symm.toContinuousLinearMap‖)
  narrow : ∀ i z, |⟪(K i).axis.vector,map i z⟫| ≤ exp (-W.val i)*‖z‖

variable (C : Compression W K)

def expanded (C : Compression W K) (X : ∀ i, (K i).Actual (s i) A (P i)) (i : I) :=
  push (C.map i) ∘ (X i).perm

structure Reading (C : Compression W K) (s : I→ℝ) (A : ℕ→ℝ)
    (P : I→Palette ι (Set ι) (Fin (n+1))) where
  valid : ∀ i, (K i).Mem (s i) A (P i)
  size : Size W N A s ι
  source : ∀ i, (K i).Actual (s i) A (P i)
  array : Fourier.Slot.Array W (tests K) (expanded C source)
  seams : ∀ i z y, (z,y)∈tests K i →
    FiniteSlot.Align (array.plot i).val (array.plot i).val z (z+y)

lemma Compression.forward (C : Compression W K) :
    Rapid.Moderate W.val (fun i => ‖(C.map i).toContinuousLinearMap‖) :=
  ⟨fun _ => norm_nonneg _,1,0,zero_le_one,le_rfl,fun i => by simpa using C.direct i⟩

theorem reading [Nonempty ι] (h : ∀ i, (K i).Mem (s i) A (P i)) (e : Size W N A s ι) :
    Nonempty (Reading C s A P) := by
  let X := fun i => Classical.choice (Fourier.Slot.Chart.realize (h i) e.nn (e.nonneg i) (e.allowed i))
  obtain ⟨u,v,_⟩ := compressed (Y:=X) (b:=b) (A:=A)
    (M:=fun i => (K i).label.walls) (K:=fun i => (K i).step)
    (l:=C.map) (v:=fun i => ((K i).label.reserved:Set ι))
    h (fun i => (K i).depth) e.low e.rapid e.nonneg (price_nn _ _ _) e.fit
    C.preserves C.forward C.inverse
  exact ⟨h,e,X,u,v⟩

theorem charted [Nonempty ι] {R : Gauge.Rates} (D : I → Localize.Gate ι N b)
    (h : ∀ i, (D i).rates=R) (j : I → ℕ)
    (he : ∀ i, (D i).scale 0 ≤ allowance ι N (Localize.envelope ι R N b))
    (hr : Assembly.Rates.Rapid W.val (fun i => (D i).bound (j i) (K i).step))
    (f : ∀ i, Color.Fits (D i) (j i) (K i).step (K i).label (P i)) :
    Nonempty (Reading C (fun i => (D i).bound (j i) (K i).step)
      (Localize.envelope ι R N b) P) := by
  apply reading _ _ (Size.high D j he hr)
  intro i
  rw [←h i]
  exact Fourier.Slot.Chart.of_gate (K i).depth (f i)

end HaefligerThurston.Paths.Spectral
