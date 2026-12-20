import PathsFrameReading

/-! Compact and zero-sheet tests for the full frame, including
actual finite and cofinite observations. -/

noncomputable section
namespace HaefligerThurston.Paths.Spectral
open Filter Real Fourier Fourier.Slot Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open Graph Graph.Color ThinArray.Slit ThinArray.Slit.Analysis
open scoped Classical Topology ContDiff RealInnerProductSpace

variable {ι I : Type} [Fintype ι] {n m b N : ℕ}
  {A B : ℕ → ℝ} {K : I → Fourier.Slot.Chart ι N b}
  {a : ThinArray.Weight I} {W : ThinArray.Witness a} {s : I → ℝ}
  {P Q : I → Palette ι (Set ι) (Fin (n+1))} {C : Compression W K}

lemma Compression.in_tube (C : Compression W K) (i : I) {z y : Space ι}
    (h : project z ∉ Localize.protect (K i).label.walls (Localize.tolerance N b) (K i).step)
    (c : Sheet.color (Sheet.index (first (K i).label) z)=∅) (l : ‖y-z‖≤Graph.band N/8) :
    C.map i y ∈ Fourier.Slot.Reading.zone K W i := by
  have v := (norm_le_norm_sub_add y z).trans
    (add_le_add l (Sheet.core_bound _ (Color.primary (K i).label) c))
  have h₁ : ‖y‖ ≤ Fourier.Slot.size ι := by
    unfold Fourier.Slot.size;linarith [(spaced N).small,Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]
  have u := ((C.map i).toContinuousLinearMap.le_opNorm y).trans
    (mul_le_of_le_one_left (norm_nonneg _) (C.direct i))
  exact ⟨u.trans h₁,(C.narrow i y).trans (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le),
    Fourier.Slot.inside (K i).cuts (K i).depth h c l (C.preserves i)⟩

namespace Reading
variable (x : Reading C s A P) (y : Reading C s A Q)

lemma compact_pair [Nonempty ι] (i : I)
    (v : ∀ h, h≠∅ → Color.Equivalent (plots (P i) h) (plots (Q i) h)) :
    Outside (Fourier.Slot.Reading.zone K W i) (expanded C x.source i) (expanded C y.source i) := by
  intro z p hz q
  let w := (C.map i).symm z
  have a : (x.source i).perm p w ≠ (y.source i).perm p w := fun b => hz (congrArg (C.map i) b)
  have l := x.size.low i
  have r : s i*A 1≤1/4 := by linarith [(spaced N).small]
  have g : project w ∉ Localize.protect (K i).label.walls (Localize.tolerance N b) (K i).step :=
    fun e => a (Fourier.Slot.equality (x.valid i) (y.valid i) r (v _ Set.univ_nonempty.ne_empty) e p)
  have u : Sheet.color (Sheet.index (first (K i).label) w)=∅ :=
    by_contra (fun t => a ((x.source i).same (y.source i) p w (v _ t)))
  exact C.in_tube i g u ((Fourier.Slot.near (U:=x.source i) (x.valid i) r q _).trans l)

lemma strip_pair (i : I) (j : ι) (r : j∈(K i).label.reserved)
    (v : ∀ h, j∉h → Color.Equivalent (plots (P i) h) (plots (Q i) h)) :
    Outside (beyond (first (K i).label) j (Graph.band N/4))
      (expanded C x.source i) (expanded C y.source i) :=
  Fourier.Slot.strip (P:=x.source i) (Q:=y.source i) (x.valid i) (y.valid i) (x.size.low i)
    (K i).depth (K i).cuts r (C.preserves i) v

lemma finite_compact [Nonempty ι] (i : I) {U : Set (Space ι)}
    (e : Fourier.Slot.Reading.zone K W i ⊆ U)
    (v : ∀ h, h≠∅ → Color.Equivalent (plots (P i) h) (plots (Q i) h)) :
    FiniteSlot.Marked U (x.array.plot i) (y.array.plot i) :=
  (x.compact_pair y i v).marked (x.array.finite i) (y.array.finite i)
    (Fourier.Slot.compact ..) e

lemma finite_strip (i : I) (j : ι) (r : j∈(K i).label.reserved)
    (v : ∀ h, j∉h → Color.Equivalent (plots (P i) h) (plots (Q i) h)) :
    FiniteSlot.Look (stripAt (first (K i).label) j) (x.array.plot i) (y.array.plot i) :=
  strip_look _ (x.array.finite i) (y.array.finite i)
    (div_pos (spaced _).pos (by norm_num)) (x.strip_pair y i j r v)

variable {l : I→ℝ} {v : Fin (m+1)→Fin (n+1)}
    (X : Reading C s A P) (Y : Reading C l B (fun i => (P i).pull v))

lemma at_face (i : I) (t : Point m) :
    expanded C Y.source i t * expanded C X.source i ((corner ∘ v) 0) =
      expanded C X.source i (bary (corner ∘ v) t) := by
  have c := (K i).cuts
  have h := (K i).depth
  have a := X.size.low i
  have u := Color.Wrapped.face (X.source i) v (Y.source i) (X.valid i)
    (Color.covers c h) (by linarith [(spaced N).small]) (by linarith [(spaced N).pos]) t
  dsimp only [expanded,Function.comp_apply]
  rw [←push_mul]
  apply congrArg
  apply Equiv.ext
  intro z
  simpa only [bary_corner,Function.comp_apply,Equiv.Perm.mul_apply] using u z

lemma faces :
    X.array.label.restrict (corner ∘ v)=Y.array.label ∧
      ∀ i, (X.array.plot i).pull (corner ∘ v)=Y.array.plot i :=
  ⟨X.array.pull Y.array _ (Eventually.of_forall (X.at_face Y)),
    fun i => X.array.finite_pull Y.array _ i (X.at_face Y i)⟩

end Reading
end HaefligerThurston.Paths.Spectral
