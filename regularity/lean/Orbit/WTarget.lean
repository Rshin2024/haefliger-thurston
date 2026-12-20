import Orbit.WAnalytic
import Orbit.WPointDef
import Orbit.WAvgs
import Orbit.WIntegrals

/-! Passing from the pointwise target of the scalar Gram estimate to
the target averaged over the finite set of bands. -/
noncomputable section
namespace HTOrbit.GridData
open MeasureTheory HTOrbit.W

variable {d : Shape} {n : ℕ} {x : E d} {r β a L Cg Ch : ℝ}
    {G : Grid d n} {g h : D d} {W V : Weight d}

theorem pointTarget_integrable (hG : GridData x r β a L G) (hg : ctrl Cg g) (hh : ctrl Ch h)
    (hW : ∀ k, k < n → Continuous (W k)) (hV : ∀ k, k < n → Continuous (V k))
    (i j : Fin d.p) : Integrable (G.pointTarget i j g h W V) := by
  change Integrable (fun y => G.pointTarget i j g h W V y)
  by_cases hij : i = j
  · simp only [Grid.pointTarget, ite_eq_left hij]
    exact (integrable_avg _ (hG.target_integrable hg hh hW hV)).const_mul _
  · simp [Grid.pointTarget, hij]

theorem target_integral (hG : GridData x r β a L G) (hg : ctrl Cg g) (hh : ctrl Ch h)
    (hW : ∀ k, k < n → Continuous (W k)) (hV : ∀ k, k < n → Continuous (V k))
    (i j : Fin d.p) : G.target i j g h W V = ∫ y, G.pointTarget i j g h W V y := by
  by_cases hij : i = j
  · simp only [Grid.target, Grid.pointTarget, ite_eq_left hij]
    rw [integral_const_mul]
    exact congrArg (fun s : ℝ => G.amp^2 / (2*(d.p:ℝ)) * s)
      (avg_integral _ (hG.target_integrable hg hh hW hV))
  · simp [Grid.target, Grid.pointTarget, hij]

end HTOrbit.GridData
