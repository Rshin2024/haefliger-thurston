import FiniteDirect.RelationsPlot
import FiniteDirect.BoxReading

/-!
# Pulling one compact parameter space coordinate back to a simplex

Only the ambient extension of the parameter map enters the regularity
argument. The two endpoints move independently in the relative simplex,
and the spatial variable is unchanged by the pullback.
-/

noncomputable section
namespace FiniteDirect.Recovery.Relations

open FiniteOrderTools FiniteGerms
open FiniteTransport Filter
open scoped Topology ContDiff

variable [FiniteDirect.Regularity] {J ι : Type} [Fintype J] [Fintype ι]
    {n k j : ℕ} {B : Board J ι k}

/-- An ambient first integral on the compact parameter space provides a transverse chart
for the induced motion of a simplex plot, including at its corners. -/
theorem chart_of_plot_view {T : X B × X B × Model n → Model n}
    {f : C(Δ j,X B)} (hf : Smooth f) (a : Δ j) {V : CV J ι n k}
    (hV : ∀ᶠ p in 𝓝 (coord (f a),(0:Model n)), ContDiffAt ℝ FiniteDirect.order V p)
    (hu : IsUnit (fderiv ℝ (fun z => V (coord (f a),z)) 0))
    (ht : Tendsto T (𝓝 (f a,f a,0)) (𝓝 0))
    (hr : ∀ᶠ p : X B × X B × Model n in 𝓝 (f a,f a,0),
      V (coord p.2.1,T p) = V (coord p.1,p.2.2)) :
    Plaque.ChartAt (data T f) a 0 := by
  obtain ⟨F,hF,eF⟩ := hf
  let A (p : Parameters j × Model n) := (F p.1,p.2)
  have hA : ContDiff ℝ FiniteDirect.order A := (hF.comp contDiff_fst).prodMk contDiff_snd
  have ha : Tendsto A (𝓝 (a.val,0)) (𝓝 (coord (f a),0)) := by
    rw [← eF a]
    exact hA.continuous.tendsto _
  let L (p : Δ j × Δ j × Model n) := (f p.1,f p.2.1,p.2.2)
  have hL : Continuous L := (f.continuous.comp continuous_fst).prodMk
    ((f.continuous.comp continuous_snd.fst).prodMk continuous_snd.snd)
  have hl : Tendsto L (𝓝 (a,a,0)) (𝓝 (f a,f a,0)) := hL.tendsto _
  refine Box.chart_of_reading (f := V ∘ A) ?_ ?_ (ht.comp hl) ?_
  · exact (ha.eventually hV).mono fun p hp => hp.comp p hA.contDiffAt
  · change IsUnit (fderiv ℝ (fun z => V (F a.val,z)) 0)
    rw [eF a]
    exact hu
  · filter_upwards [hl.eventually hr] with p hp
    change V (F p.2.1.val,T (L p)) = V (F p.1.val,p.2.2)
    rw [eF p.2.1,eF p.1]
    exact hp

end FiniteDirect.Recovery.Relations
