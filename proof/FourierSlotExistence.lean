import FourierSlotSemantics
/-!
# Arbitrary smooth tail labels have uniformly small finite representatives before any discard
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



variable {f : I→Point n→Ports σ→Ports σ}
omit [DecidableEq ι] in
lemma unchart (e : ThinArray.Extension W (fun i t z => f i t z-z)) :
    ThinArray.Extension W (fun i t z => (frame σ).symm (f i t (frame σ z))-z) := by
  obtain ⟨u,b,p⟩ := e
  let L := (ContinuousLinearMap.id ℝ (Param n)).prodMap (split (Base σ)).toContinuousLinearMap
  have e₀ := ((b.translate (fun _ => ((0:Param n),offset (first σ) (Base σ)))).pre L).post
    (split (Base σ)).symm.toContinuousLinearMap
  refine ⟨_,e₀,?_⟩
  filter_upwards [p] with i h
  intro t z
  change (split (Base σ)).symm
    (u i (0+t.val,offset (first σ) (Base σ)+split (Base σ) z))=_
  rw [zero_add,add_comm _ (split (Base σ) z),h]
  change (split (Base σ)).symm (f i t (frame σ z)-(split (Base σ) z+
    offset (first σ) (Base σ)))=(split (Base σ)).symm (f i t (frame σ z)-
      offset (first σ) (Base σ))-z
  rw [add_comm (split (Base σ) z),←sub_sub,map_sub _ _ (split (Base σ) z),
    ContinuousLinearEquiv.symm_apply_apply]

omit [DecidableEq ι] in
lemma eventually_valid [Nonempty ι] {p : I→Point n→Space ι→Space ι}
    (e : ThinArray.Extension W (fun i t z => p i t z-z))
    (b : ∀ᶠ i in cofinite, ∀ z, p i (AffinePlot.last n) z=z) :
    ∀ᶠ i in cofinite, ∃ x : FiniteSlot.Plot (Space ι) n, ∀ t z, x.val t z=p i t z := by
  obtain ⟨u,hu,y⟩ := e
  choose cost r g using hu.norm
  filter_upwards [b,y,Rapid.rate_little W.diverge (r 1) (by norm_num : (0:ℝ)<1/2)]
    with i a h l
  have q := Gauge.vertical_smooth (hu.smooth i)
  have v : Rapid.Size ((Gauge.vertical (u i)+id)-id) 1 (1/2) := by
    rw [add_sub_cancel_right]
    exact (Gauge.vertical_size (hu.smooth i) (g 1 i)).mono le_rfl l
  obtain ⟨f,hf,_⟩ := Gauge.perturb (q.add contDiff_id) v
  change ⇑f=Gauge.vertical (u i)+id at hf
  let x := (fun t : Point n => fiber hf t.val)
  have hx (t z) : x t z=p i t z := by
    change u i (t.val,z)+z=_
    rw [h];exact sub_add_cancel _ _
  have x₀ : x (AffinePlot.last n)=1 := Equiv.ext fun z => (hx _ _).trans (a z)
  have x₁ : small 1 (fun n => cost n i) x := by
    refine ⟨u i,hu.smooth i,fun n => ?_,?_⟩
    · rw [one_mul];exact g n i
    intro t z
    rw [h];change _=x t z-z
    rw [hx]
  exact ⟨⟨x,(Slot.valid x₁ (fun n => (g n i 0).nonneg) zero_le_one
    (by rw [one_mul];exact l)).1,x₀⟩,hx⟩

theorem representative [Nonempty ι] (X : (Model σ β).Plot n) :
    ∃ F : I→FiniteSlot.Plot (Space ι) n, represent X F := by
  obtain ⟨W,f,h,e⟩ := SmoothFamily.represents (p:=fun t => (X.val t).val) X.good
  have b : ∀ᶠ i in cofinite, ∀ z,
      (frame σ).symm (f i (AffinePlot.last n) (frame σ z))=z := by
    have y := h (fun _ => AffinePlot.last n)
    dsimp only at y
    rw [X.based] at y
    filter_upwards [y,Describes.one β (Ports σ)] with i u v
    intro z
    have a := (u (frame σ z)).symm.trans (v (frame σ z))
    exact (congrArg (frame σ).symm a).trans (Equiv.symm_apply_apply ..)
  have v := eventually_valid (unchart (σ:=σ) e) b
  let p := fun i (x : FiniteSlot.Plot (Space ι) n) =>
    ∀ t z, x.val t z=(frame σ).symm (f i t (frame σ z))
  let y := fun i => if h : ∃ x,p i x then h.choose else FiniteSlot.Plot.base
  refine ⟨y,fun t => (h t).congr ?_⟩
  filter_upwards [v] with i u
  have w : p i (y i) := by rw [show y i=_ from dite_eq_left (show ∃ x,p i x from u)];exact u.choose_spec
  intro z
  change f i (t i) z=frame σ ((y i).val (t i) ((frame σ).symm z))
  rw [w,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end Boxes

end HaefligerThurston.Fourier.Slot
