import FourierSlotRealize
import PlaceInitialLinear
/-!
# Linear compression of the actual permutation plots, with varying norms on the enlarged slots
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

open ThinArray ThinArray.Slit
variable {I : Type} {a : Weight I} {W : Witness a} {s : I→ℝ}
    {F : I→Point n→Equiv.Perm (Space ι)} {L : Space ι ≃L[ℝ] Space ι}
    {C : I→Set (Space ι × Space ι)}


def push (L : Space ι ≃L[ℝ] Space ι) (v : Equiv.Perm (Space ι)) :=
  L.symm.toEquiv.trans (v.trans L.toEquiv)

omit [Fintype ι] in
lemma push_apply (L : Space ι ≃L[ℝ] Space ι) (v : Equiv.Perm (Space ι)) (x : Space ι) :
    push L v x = L (v (L.symm x)) := rfl

omit [Fintype ι] in
lemma push_inv (L : Space ι ≃L[ℝ] Space ι) (v : Equiv.Perm (Space ι)) :
    push L v⁻¹ = (push L v)⁻¹ := rfl

omit [Fintype ι] in
lemma push_mul (L : Space ι ≃L[ℝ] Space ι) (u v : Equiv.Perm (Space ι)) :
    push L (u*v) = push L u * push L v := by
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.mul_apply,push_apply,push_apply,push_apply,Equiv.Perm.mul_apply,
    ContinuousLinearEquiv.symm_apply_apply]

omit [Fintype ι] in
lemma push_one (L : Space ι ≃L[ℝ] Space ι) : push L 1=1 :=
  Equiv.ext (fun _ => L.apply_symm_apply _)

lemma push_shift {p : Param n→Equiv.Perm (Space ι)}
    (h : FiniteSlot.Bounded (FiniteSlot.shift p)) (L : Space ι ≃L[ℝ] Space ι) :
    FiniteSlot.Bounded (FiniteSlot.shift (push L ∘ p)) := by
  let U := (ContinuousLinearMap.id ℝ (Param n)).prodMap L.symm.toContinuousLinearMap
  have e : FiniteSlot.shift (push L ∘ p)=L.toContinuousLinearMap ∘
      (FiniteSlot.shift p ∘ U) := by
    funext z
    change L (p z.1 (L.symm z.2))-z.2=L (p z.1 (L.symm z.2)-L.symm z.2)
    rw [map_sub,ContinuousLinearEquiv.apply_symm_apply]
  rw [e]
  exact (h.pre U).post _

lemma push_valid (h : FiniteSlot.Valid x) (L : Space ι ≃L[ℝ] Space ι) :
    FiniteSlot.Valid (push L ∘ x) := by
  obtain ⟨U,k,v⟩ := h
  exact ⟨_,⟨push_shift k.forward L,push_shift k.inverse L⟩,fun t => congrArg _ (v t)⟩

lemma push_series (l : I→Space ι ≃L[ℝ] Space ι)
    (hu : Rapid.Moderate W.val (fun i => ‖(l i).toContinuousLinearMap‖))
    (hz : Rapid.Moderate W.val (fun i => ‖(l i).symm.toContinuousLinearMap‖))
    (e : ThinArray.Extension W (fun i t z => F i t z-z)) :
    ThinArray.Extension W (fun i t z => push (l i) (F i t) z-z) := by
  obtain ⟨u,h,v⟩ := e
  have b := Placement.Linear.Initial.pre h _ (Placement.Linear.Initial.product_cost
    (w:=W) (Param n) (fun i => (l i).symm.toContinuousLinearMap) hz)
  refine ⟨_,Placement.Linear.Initial.post b _ hu,?_⟩
  filter_upwards [v] with i hi
  intro t z
  change l i (u i (t.val,(l i).symm z))=l i (F i t ((l i).symm z))-z
  rw [hi];simp only [map_sub,ContinuousLinearEquiv.apply_symm_apply]

lemma Array.push (u : Array W C F) (l : I→Space ι ≃L[ℝ] Space ι)
    (hu : Rapid.Moderate W.val (fun i => ‖(l i).toContinuousLinearMap‖))
    (hz : Rapid.Moderate W.val (fun i => ‖(l i).symm.toContinuousLinearMap‖))
    {C' : I→Set (Space ι × Space ι)} (e : fit (fun i => Slot.push (l i) ∘ F i) C') :
    Array W C' (fun i => Slot.push (l i) ∘ F i) :=
  ⟨fun i => push_valid (u.finite i) _,push_series l hu hz u.rapid,e⟩


end HaefligerThurston.Fourier.Slot
