import FiniteDirect.Order
import FiniteDirect.BoxData
import FiniteDirect.FrameParamInverse

/-!
# Recognizing a local transport by a single transverse first integral

A local smooth function with invertible spatial derivative supplies
both chart maps. The transport is only required to preserve the
function and tend to the initial point as both parameters approach
the same center.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box
open Plaque Filter
open scoped Topology ContDiff

variable {n k m j : ℕ} {R S : Region n} {T U W : Data n k}

open FiniteOrderTools.FiniteGerms.Front

def Reads (f : ChartMap n k) (T : Data n k) (a : Δ k) (x : E n) : Prop :=
  ∀ᶠ p : Δ k × Δ k × E n in 𝓝 (a,a,x),
    f (p.2.1.val,T p.1 p.2.1 p.2.2) = f (p.1.val,p.2.2)

lemma chart_of_centered {a : Δ k} {x : E n} {f g : ChartMap n k}
    (hg : PairAt f g a.val x) (he : f (a.val,x) = x)
    (ht : Tendsto (fun p : Δ k × Δ k × E n => T p.1 p.2.1 p.2.2) (𝓝 (a,a,x)) (𝓝 x))
    (hr : Reads f T a x) : ChartAt T a x := by
  have h₂ := hg.back
  have h₃ := hg.right
  have h₄ := hg.cancel
  rw [he] at h₂ h₃ h₄
  obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp (hg.smooth.and h₂)
  refine ⟨f,g,⟨W,ho,hx,fun _ hz => (hw hz).1.contDiffWithinAt,
    fun _ hz => (hw hz).2.contDiffWithinAt⟩,⟨he,h₄⟩,?_,?_⟩
  · have h : Continuous (fun p : Δ k × E n => (p.1.val,p.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact (h.tendsto (a,x)).eventually (h₃.and hg.left)
  · have hb : Tendsto (fun p : Δ k × Δ k × E n => p.2.1.val) (𝓝 (a,a,x)) (𝓝 a.val) :=
      (continuous_subtype_val.comp continuous_snd.fst).tendsto _
    filter_upwards [hr,(hb.prodMk_nhds ht).eventually hg.left] with p hp h'
    exact h'.symm.trans (congrArg (fun y => g (p.2.1.val,y)) hp)

lemma chart_of_reading {a : Δ k} {x : E n} {f : ChartMap n k}
    (hs : ∀ᶠ p in 𝓝 (a.val,x), ContDiffAt ℝ FiniteDirect.order f p)
    (hu : IsUnit (fderiv ℝ (fun z => f (a.val,z)) x))
    (ht : Tendsto (fun p : Δ k × Δ k × E n => T p.1 p.2.1 p.2.2) (𝓝 (a,a,x)) (𝓝 x))
    (hr : Reads f T a x) : ChartAt T a x := by
  let v := x - f (a.val,x)
  let F (p : Parameters k × E n) := f p + v
  have h : ∀ᶠ p in 𝓝 (a.val,x), ContDiffAt ℝ FiniteDirect.order F p :=
    hs.mono fun _ h => h.add contDiffAt_const
  have hd := ((hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp
    x (f:=fun z => (a.val,z)) (hasFDerivAt_prodMk_right (𝕜:=ℝ) a.val x))
  have hf : fderiv ℝ (fun z => F (a.val,z)) x = fderiv ℝ (fun z => f (a.val,z)) x :=
    (hd.add_const v).fderiv.trans hd.fderiv.symm
  obtain ⟨g,hg⟩ := inverse_at h (hf.symm ▸ hu)
  apply chart_of_centered hg (show F (a.val,x) = x from add_sub_cancel _ _) ht
  exact hr.mono fun _ h => congrArg (fun y => y + v) h

end FiniteTransport.Box
