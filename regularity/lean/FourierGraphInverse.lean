import FourierGraphCompose
import SlitInverseCost
/-!
# Joint inversion of a family of normalized small lifts
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

open ThinArray.Slit.Analysis

def Controlled (d : ℝ) (A : ℕ→ℝ) (g : Point n→Lifts ι) :=
  Gauge.Extension d A (fun t => displacement (g t))

lemma Controlled.slice (e : Controlled d A g) (t : Point n) (r : ℕ) :
    torusGauge (g t) r ≤ d*A r := by
  obtain ⟨U,hU,hc,h⟩ := e
  let V := fun z : ambient n ι => U ((t.val,(0:Space ι))+z)
  have hs : ContDiff ℝ ∞ V := hU.comp (contDiff_const.add contDiff_id)
  have hb : Size V r (d*A r) := by
    intro z i hi
    unfold V;rw [iteratedFDeriv_comp_add_left]
    exact hc r _ i hi
  have he : displacement (g t) = V ∘ ContinuousLinearMap.inr ℝ (Param n) (Space ι) := by
    funext x
    change _ = U ((t.val,(0:Space ι))+((0:Param n),x))
    rw [Prod.mk_add_mk,zero_add,add_zero,h]
  apply torusGauge_le
  rw [he]
  exact Gauge.pre (ContinuousLinearMap.norm_inr_le_one ..) hs hb

lemma inverse_equation {E : Type} [NormedAddCommGroup E] {V : E→E} {f : E ≃ₜ E}
    (h : ⇑f = V + id) : ⇑f.symm-id = -(V ∘ ((⇑f.symm-id) + id)) := by
  rw [sub_add_cancel]
  funext z
  have e := f.apply_symm_apply z
  rw [h,Pi.add_apply,id_eq] at e
  rw [Pi.sub_apply,id_eq,Pi.neg_apply,Function.comp_apply]
  exact (congrArg (fun a => f.symm z-a) e.symm).trans (by abel)

theorem Controlled.inverse (e : Controlled d A g)
    (ha : ∀ r, 0≤A r) (hd : 0≤d) (hu : d≤1) (hh : d*A 1≤1/2) :
    Controlled d (fee A) (fun t => (g t)⁻¹) := by
  obtain ⟨U,hU,hc,h⟩ := e
  let Y := Gauge.vertical U
  have hy : ContDiff ℝ ∞ Y := Gauge.vertical_smooth hU
  have he (r) : Size Y r (d*A r) := Gauge.vertical_size hU (hc r)
  have hv : Size ((Y+id)-id) 1 (1/2) := by
    rw [add_sub_cancel_right];exact (he 1).mono le_rfl hh
  obtain ⟨f,hf,hi⟩ := Gauge.perturb (hy.add contDiff_id) hv
  have hb : ContDiff ℝ ∞ (⇑f.symm-id) := hi.sub contDiff_id
  let L := ContinuousLinearMap.snd ℝ (Param n) (Space ι)
  refine ⟨L ∘ (⇑f.symm-id),L.contDiff.comp hb,fun r =>
    Gauge.post (ContinuousLinearMap.norm_snd_le ..) hb
      (inverse_fee hy hb (inverse_equation hf) ha hd hu hh he r),?_⟩
  intro t x
  have eq : f.symm (t.val,x) = (t.val,action (g t)⁻¹ x) := by
    apply f.injective
    rw [f.apply_symm_apply,hf]
    symm
    apply (Gauge.vertical_eq (g:=g t) (h t (action (g t)⁻¹ x))).trans
    have z : action (g t) (action (g t)⁻¹ x) = x := by simpa using action_inv (g t)⁻¹ x
    rw [z]
  rw [Function.comp_apply,Pi.sub_apply,eq]
  rfl

end HaefligerThurston.Fourier.Graph
