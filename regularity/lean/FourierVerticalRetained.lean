import FourierVerticalJoined
/-!
# All retained seams remain true seams of the original chart at its original resolution
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

open Graph Graph.Color
open scoped Diagram
namespace View
variable [DecidableEq ι] [Nonempty ι] {N : ℕ}
    {X Y : Stage ι I} {K : I→Slot.Chart ι N b} (H : View X K)
    {W : Witness a} {C : Paths.Spectral.Compression W K}
    {D : I→ℝ} {P : I→Sheets.Paint ι n} (x : Paths.Spectral.Reading C D A P)
    (u : Actor a X Y r) (i : I)
    {M : Graph.Model ι (Fin (r+1))} {g : Point r→Lifts ι} {R : Space ι≃L[ℝ]Space ι}

include H in
omit [DecidableEq ι] [Nonempty ι] in
lemma transport (h : Link X Y) :
    Sheet.seam Y.anchor (Graph.band N/2) ⊆
      Localize.protect (K i).label.walls (Localize.tolerance N b) (K i).step := by
  intro z hz
  obtain ⟨j,t⟩ := Set.mem_iUnion.mp hz
  obtain ⟨l,e,v⟩ := h.keep j _ (Y.covers j trivial)
  obtain ⟨k,p,w⟩ := H.wall i j l e
  refine ⟨(j,k),p,Localize.collar_mono (Localize.margin_ge (K i).depth) ?_⟩
  change z∈collarAt j (Graph.center N k) _
  rw [←w,v]
  exact t

include H in
omit [DecidableEq ι] [Nonempty ι] in
lemma fixed (h : Link X Y) : ∀ j∉((K i).label.reserved:Set ι),
    Y.anchor j = first (K i).label j := by
  intro j e
  rw [H.reserve] at e
  rw [H.start]
  exact h.fixed j e

include H in
omit [DecidableEq ι] [Nonempty ι] in
lemma changed (h : Link X Y) (y : Wrapped Y.anchor Sheet.color (D i) B (P i))
    (t : Point n) (z : Space ι) :
    Slot.push (C.map i) (y.perm t) z-z =
      Paths.Spectral.expanded C x.source i t (Sheet.change Y.anchor X.anchor z)-
        Sheet.change Y.anchor X.anchor z := by
  rw [←H.start i]
  exact (Slot.transfer (x:=y) (y:=x.source i) (C.preserves i) (H.fixed i h) t z).symm

omit [DecidableEq ι] [Nonempty ι] in
lemma combine_on (f : ∀ t z, u.g i t z=R (action (g t) ((C.map i).symm z)))
    (y : Wrapped Y.anchor Sheet.color (D i) B (P i))
    (s : Fin (m+1)→(Fin (r+1)×Fin (n+1))) (t : Point m) :
    u.g i (bary (corner ∘ (Prod.fst ∘ s)) t) *
      Slot.push (C.map i) (y.perm (bary (corner ∘ (Prod.snd ∘ s)) t)) =
      OnPaint.joined R g y.perm s t * (C.map i).symm.toEquiv := by
  apply Equiv.ext
  intro z
  rw [Equiv.Perm.mul_apply,f,Slot.push_apply,ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem execute (s : Fin (m+1)→(Fin (r+1)×Fin (n+1)))
    (hh : ∀ t, (torus ι).ρ (g t)=Graph.sample M id t)
    (l : ∀ t, torusGauge (g t) 1≤Graph.band N/8)
    (f : ∀ t z, u.g i t z=R (action (g t) ((C.map i).symm z))) :
    Slot.Develop.decode Y.anchor R ((Color.join M (P i)).pull s)=
      u.execute i ((H.entry x).allowed i)
        (corner ∘ (Prod.fst ∘ s)) (corner ∘ (Prod.snd ∘ s)) := by
  have a := x.size.low i
  have e : D i*A 1 ≤1/4 := by linarith [(spaced N).small]
  have v : Color.Good _ _ _ (P i) := x.valid i
  have p := H.transport i u.link
  obtain ⟨y⟩ := v.unwrap p e (Color.half_pos N) (Color.half_small N) Sheet.color
  apply OnPaint.joined_decode (v.sheets p e) hh l (by linarith [(spaced N).small])
    (by linarith [(spaced N).pos]) y.spec s
  intro t
  have b : Vertical.Fits X (x.array.plot i) := (H.entry x).allowed i
  change (u.execute i b (corner ∘ (Prod.fst ∘ s)) (corner ∘ (Prod.snd ∘ s))).val t=_
  rw [u.execute_raw (p:=Paths.Spectral.expanded C x.source i)
    (q:=fun t => Slot.push (C.map i) (y.perm t)) i b (H.patched x i)
    (motion_bound x i) (fun _ => rfl) (H.changed x i u.link y)]
  rw [combine_on u i f y s t]
  have o := combine_on u i f y s (AffinePlot.last m)
  rw [AffinePlot.last,bary_corner,bary_corner] at o
  rw [o,mul_inv_rev,←mul_assoc,mul_inv_cancel_right]

end View

end HaefligerThurston.Fourier.Vertical
