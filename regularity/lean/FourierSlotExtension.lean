import FourierGraphColorMotion
import FiniteSlotModel
/-!
# A small joint displacement chart gives a full finite-slot plot and bounded inverse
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

open FiniteSlot
variable {f : Gauge.Total ι n ≃ₜ Gauge.Total ι n} {U : Gauge.Total ι n→Space ι}

lemma fiber_eq (h : ⇑f=Gauge.vertical U+id) (p : Param n) (z : Space ι) :
    f (p,z)=(p,U (p,z)+z) := by
  rw [h]
  change (0,U (p,z))+(p,z)=_
  rw [Prod.mk_add_mk,zero_add]

lemma fiber_inv (h : ⇑f=Gauge.vertical U+id) (p : Param n) (z : Space ι) :
    f.symm (p,z)=(p,(f.symm (p,z)).2) := by
  refine Prod.ext ?_ rfl
  have e := congrArg Prod.fst (f.apply_symm_apply (p,z))
  rw [h] at e
  change 0+(f.symm (p,z)).1=p at e
  simpa only [zero_add] using e

def fiber (h : ⇑f=Gauge.vertical U+id) (p : Param n) : Equiv.Perm (Space ι) where
  toFun z := U (p,z)+z
  invFun z := (f.symm (p,z)).2
  left_inv z := congrArg Prod.snd ((congrArg f.symm (fiber_eq h p z).symm).trans
    (f.symm_apply_apply _))
  right_inv z := congrArg Prod.snd (((fiber_eq h p _).symm.trans
    (congrArg f (fiber_inv h p z).symm)).trans (f.apply_symm_apply _))

lemma shift_forward (h : ⇑f=Gauge.vertical U+id) : shift (fiber h)=U :=
  funext (fun _ => add_sub_cancel_right _ _)

lemma shift_reverse (h : ⇑f=Gauge.vertical U+id) :
    shift (fiber h)⁻¹ =
      (ContinuousLinearMap.snd ℝ (Param n) (Space ι)) ∘ (⇑f.symm-id) := rfl

def small (d : ℝ) (A : ℕ→ℝ) (x : Point n→Equiv.Perm (Space ι)) :=
  Gauge.Extension d A (fun t => ⇑(x t)-id)

theorem valid [Nonempty ι] (h : small d A x)
    (ha : ∀ r, 0≤A r) (hd : 0≤d) (l : d*A 1≤1/2) :
    Valid x ∧ small d (ThinArray.Slit.Analysis.price d A) x⁻¹ := by
  obtain ⟨U,hU,b,e⟩ := h
  have hy := Gauge.vertical_smooth hU
  have he (r) := Gauge.vertical_size hU (b r)
  have hv : Rapid.Size ((Gauge.vertical U+id)-id) 1 (1/2) := by
    rw [add_sub_cancel_right];exact (he 1).mono le_rfl l
  obtain ⟨f,hf,hi⟩ := Gauge.perturb (hy.add contDiff_id) hv
  change ⇑f=Gauge.vertical U+id at hf
  have hs : ContDiff ℝ ∞ (⇑f.symm-id) := hi.sub contDiff_id
  have hb := inverse_price hy hs (Graph.inverse_equation hf) ha hd le_rfl l he
  have forward : Bounded (shift (fiber hf)) := by
    rw [shift_forward];exact Bounded.of_size hU (fun r => ⟨_,b r⟩)
  have rev : ContDiff ℝ ∞ (shift (fiber hf)⁻¹) := by
    rw [shift_reverse];exact (ContinuousLinearMap.snd ..).contDiff.comp hs
  have bk (r) : Rapid.Size (shift (fiber hf)⁻¹) r (d*ThinArray.Slit.Analysis.price d A r) := by
    rw [shift_reverse];exact Gauge.post (ContinuousLinearMap.norm_snd_le ..) hs (hb r)
  have t (s : Point n) : fiber hf s.val=x s := by
    apply Equiv.ext;intro z
    change U (s.val,z)+z=x s z
    rw [e];exact sub_add_cancel _ _
  refine ⟨⟨_,⟨forward,Bounded.of_size rev (fun r => ⟨_,bk r⟩)⟩,t⟩,_,rev,bk,?_⟩
  intro s z
  change (fiber hf s.val)⁻¹ z-z=(x s)⁻¹ z-z
  rw [t]


end HaefligerThurston.Fourier.Slot
