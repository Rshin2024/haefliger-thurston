import Pair.WAnalytic
import Pair.WPointDef
import Pair.WAvgs
import Pair.FTotal
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Passing from the pointwise target of the scalar Gram estimate to
the target averaged over the finite set of bands. -/
noncomputable section
namespace HTPair.GridData
open MeasureTheory Metric HTPair.W

variable {d : Shape} {n : ℕ} {x : E d} {r β a L Cg Ch : ℝ}
    {G : Grid d n} {g h : D d} {W V : Mask d}

theorem target_integrable (hG : GridData x r β a L G) (hg : ctrl Cg g) (hh : ctrl Ch h)
    (hW : ∀ k, k < n → Continuous (Function.uncurry (W k)))
    (hV : ∀ k, k < n → Continuous (Function.uncurry (V k))) (k : Fin n) :
    Integrable (fun y => G.total (g y)^2 * near n k.val (g y) (h y) *
      (∫ q, W k.val y q * V k.val y q ∂law d)) := by
  have hc : Continuous (fun y => ∫ q, W k.val y q * V k.val y q ∂law d) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := law d)
        (f := fun y q => W k.val y q * V k.val y q)
        ((hW k k.isLt).mul (hV k k.isLt)) isCompact_univ)
  have hn : Continuous (fun y => near n k.val (g y) (h y)) := by
    have cg := hg.1.regular.continuous
    have ch := hh.1.regular.continuous
    unfold near
    fun_prop
  apply ((((hG.total_cont.comp hg.1.regular.continuous).pow 2).mul hn).mul
    hc).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro ((isCompact_closedBall x r).image hg.2.regular.continuous)
  intro y hy
  have ho : g y ∉ closedBall x r := fun he => hy ⟨g y, he, g.symm_apply_apply y⟩
  simp [hG.total_out _ ho]

theorem pointTarget_integrable (hG : GridData x r β a L G) (hg : ctrl Cg g) (hh : ctrl Ch h)
    (hW : ∀ k, k < n → Continuous (Function.uncurry (W k)))
    (hV : ∀ k, k < n → Continuous (Function.uncurry (V k)))
    (i j : Fin d.p) : Integrable (G.pointTarget i j g h W V) := by
  change Integrable (fun y => G.pointTarget i j g h W V y)
  by_cases hij : i = j
  · simp only [Grid.pointTarget, ite_eq_left hij]
    exact (integrable_avg _ (hG.target_integrable hg hh hW hV)).const_mul _
  · simp [Grid.pointTarget, hij]

theorem target_integral (hG : GridData x r β a L G) (hg : ctrl Cg g) (hh : ctrl Ch h)
    (hW : ∀ k, k < n → Continuous (Function.uncurry (W k)))
    (hV : ∀ k, k < n → Continuous (Function.uncurry (V k)))
    (i j : Fin d.p) : G.target i j g h W V = ∫ y, G.pointTarget i j g h W V y := by
  by_cases hij : i = j
  · simp only [Grid.target, Grid.pointTarget, ite_eq_left hij]
    rw [integral_const_mul]
    exact congrArg (fun s : ℝ => G.amp^2 / (2*(d.p:ℝ)) * s)
      (avg_integral _ (hG.target_integrable hg hh hW hV))
  · simp [Grid.target, Grid.pointTarget, hij]

end HTPair.GridData
