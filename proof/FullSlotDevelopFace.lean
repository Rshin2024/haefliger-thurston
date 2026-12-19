import FullSlotDevelop

/-!
# Face and repeated-vertex identities from one actual parent realization

Each face is obtained by substituting its parameters and applying a
constant right translation. A new smallness bound for that face is
unnecessary in this calculation.
-/

noncomputable section
namespace HaefligerThurston.Fourier.Slot.Develop
open Filter Real Smooth AffinePlot AffinePlot.Sheets
open scoped Classical Topology ContDiff RealInnerProductSpace
open Graph Graph.Color FreeAbelianGroup

variable {ι : Type} [Fintype ι] {n m : ℕ}
  {a : ι → ℝ} {L : Space ι ≃L[ℝ] Space ι} {P : Sheets.Paint ι n}
  {u : Point n → Equiv.Perm (Space ι)} {ρ d : ℝ} {A : ℕ → ℝ}
  {E : Set (Graph.Ω ι)}

structure Eligible (a : ι → ℝ) (L : Space ι ≃L[ℝ] Space ι) (P : Sheets.Paint ι n) : Prop where
  realized : ∃ u, Represents a L P u
  safe : ∃ (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ → ℝ) (ρ : ℝ),
    Color.Good E d A P ∧ Sheet.seam a ρ ⊆ E ∧ d*A 1 ≤ 1/8 ∧ d*A 1 ≤ ρ

lemma pulled_value (h : Represents a L P u) (g : Color.Good E d A P)
    (he : Sheet.seam a ρ ⊆ E) (hv : d*A 1 ≤ 1/8) (hs : d*A 1 ≤ ρ)
    (v : Fin (m+1) → Fin (n+1)) (t : Point m) (z : Space ι) :
    value a L (P.pull v) t (u (bary (corner ∘ v) (corner 0)) z) =
    u (bary (corner ∘ v) t) z := by
  have e : plots (P.pull v) = fun i => plots P i ∘ bary (corner ∘ v) := funext (plots_pull P v)
  rw [h.2,h.2,value,value,value,ContinuousLinearEquiv.symm_apply_apply,e,
    Sheet.face (g.sheets he (hv.trans (by norm_num))) hv hs]

theorem pull (h : Eligible a L P) (v : Fin (m+1) → Fin (n+1)) :
    decode a L (P.pull v) = (decode a L P).pull (corner ∘ v) := by
  obtain ⟨⟨u,hu⟩,_,_,_,_,g,he,hv,hs⟩ := h
  let q := bary (corner ∘ v) (corner 0)
  let w : Point m → Equiv.Perm (Space ι) :=
    fun t => u (bary (corner ∘ v) t) * (u q)⁻¹
  have hw : Represents a L (P.pull v) w := by
    refine ⟨(hu.1.pull _).mul (hu.1.inv.atTime q),?_⟩
    intro t z
    obtain ⟨y,rfl⟩ := (u q).surjective z
    change u (bary _ t) ((u q).symm (u q y)) = _
    rw [Equiv.symm_apply_apply]
    exact (pulled_value hu g he hv hs v t y).symm
  rw [correct _ _ hw,correct _ _ hu,FiniteSlot.Plot.pull_normalize]
  exact FiniteSlot.Plot.normalize_eq _ _ ⟨(u q)⁻¹,fun _ => rfl⟩

variable {I : Type} {N b : ℕ} {K : I → Slot.Chart ι N b} {β : ThinArray.Weight I}
  {W : ThinArray.Witness β} {s : I → ℝ} {F : I → Sheets.Paint ι n}

lemma eligible (x : Reading W s A K F) (i : I) :
    Eligible (Color.first (K i).label) (zoom K W i) (F i) := by
  have h := x.size.low i
  refine ⟨⟨_,witness x i⟩,_,_,_,_,x.valid i,Color.covers (K i).cuts (K i).depth,?_,?_⟩
  · linarith [(spaced N).small]
  linarith [(spaced N).pos]

end HaefligerThurston.Fourier.Slot.Develop
