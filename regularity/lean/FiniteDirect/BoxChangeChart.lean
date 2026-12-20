import FiniteDirect.Order
import FiniteDirect.BoxChange

/-! Transporting a defining chart by a fixed change of spatial variable. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box
open Plaque Filter
open scoped Topology ContDiff

variable {n k m j : ℕ} {R S : Region n} {T U W : Data n k}

open FiniteOrderTools Strip

open FiniteOrderTools.FiniteGerms (Chart derivative germ)
namespace Change
variable (f : Chart (E n)) {a : Δ k} {x : E n} 

variable {φ ψ : ChartMap n k}

def product (f : Chart (E n)) (p : Parameters k × E n) := (p.1,f.map p.2)

lemma smooth (hx : x ∈ f.map.source) (h : ChartData T a (f.map x) φ ψ) :
    ∀ᶠ p in 𝓝 (a.val,x), ContDiffAt ℝ FiniteDirect.order (φ ∘ product f) p := by
  have c : ContinuousAt (product f) (a.val,x) :=
    continuousAt_fst.prodMk ((f.map.continuousAt hx).comp continuousAt_snd)
  have hs := (Fold.Regular.of_chart (p:=(a,f.map x)) h).smooth
  have s : ∀ᶠ y in 𝓝 (product f (a.val,x)), ContDiffAt ℝ FiniteDirect.order φ y := hs
  filter_upwards [c.eventually s,continuousAt_snd.eventually
    (f.map.open_source.eventually_mem hx)] with p hp hw
  exact hp.comp _ (contDiffAt_fst.prodMk
    ((f.smooth.contDiffAt (f.map.open_source.mem_nhds hw)).comp _ contDiffAt_snd))

lemma invert (hx : x ∈ f.map.source) (h : ChartData T a (f.map x) φ ψ) :
    IsUnit (fderiv ℝ (fun y => (φ ∘ product f) (a.val,y)) x) := by
  have hg := Fold.Regular.of_chart (p:=(a,f.map x)) h
  have hc := (f.smooth.differentiableOn (by simp)).differentiableAt
    (f.map.open_source.mem_nhds hx)
  have hp : DifferentiableAt ℝ (Fold.slice φ a) (f.map x) :=
    (hg.smooth.self_of_nhds.comp (f.map x) (f:=fun y => (a.val,y))
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  change IsUnit (fderiv ℝ ((Fold.slice φ a) ∘ f.map) x)
  rw [fderiv_comp x hp hc]
  exact hg.invert.mul (derivative (germ f x hx)).isUnit

lemma chart (hx : x ∈ f.map.source) (h : ChartAt T a (f.map x)) :
    ChartAt (wrap f T) a x := by
  have hy := (tend h).comp (input f a hx)
  have ht := carries_near f hx h
  obtain ⟨φ,ψ,hc⟩ := h
  apply chart_of_reading (smooth f hx hc) (invert f hx hc) ht
  have hs := input f a hx
  have hv := ((hs.fst_nhds.prodMk_nhds hs.snd_nhds.snd_nhds).prodMk_nhds
    (hs.snd_nhds.fst_nhds.prodMk_nhds hy)).eventually (Fold.Reads.of_chart
      (p:=(a,f.map x)) hc)
  filter_upwards [inside f a hx,hy.eventually (f.map.open_target.eventually_mem
    (f.map.map_source hx)),hv] with p hp ho he
  change φ (p.2.1.val,f.map (wrap f T p.1 p.2.1 p.2.2)) = φ (p.1.val,f.map p.2.2)
  rw [wrap_apply f _ _ _ hp]
  have h' : T p.1 p.2.1 (f.map p.2.2) ∈ f.map.target := ho
  rw [f.map.right_inv h']
  exact (he.mp rfl).symm

lemma horizontal_outside {C : Set (E n)} (hC : IsClosed C)
    (hc : ∀ y ∈ f.map.source, y ∉ C → ∀ s t, T s t (f.map y) = f.map y)
    (a : Δ k) (hx : x ∉ C) :
    Here (wrap f T) (Plaque.constant n k) a x := by
  have hm : ∀ᶠ p in 𝓝 (atPt a x), p.2.2 ∉ C :=
    (continuous_snd.snd.tendsto (atPt a x)).eventually (hC.isOpen_compl.eventually_mem hx)
  filter_upwards [hm] with p hp
  by_cases hj : p.2.2 ∈ f.map.source
  · rw [wrap_apply f _ _ _ hj,hc _ hj hp _ _]
    exact f.map.left_inv hj
  exact wrap_out f _ _ _ hj

end Change

end FiniteTransport.Box
