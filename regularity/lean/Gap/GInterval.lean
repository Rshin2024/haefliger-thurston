import Gap.GBase
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! # Inner products and continuity of moving interval indicators in real L² -/
noncomputable section
namespace Gap
open MeasureTheory
open scoped InnerProductSpace

theorem indIco_ae (a b : ℝ) :
    ⇑(indIco a b) =ᵐ[volume] (Set.Ico a b).indicator (fun _ => (1 : ℝ)) :=
  indicatorConstLp_coeFn

theorem indIco_inner (a b c d : ℝ) :
    ⟪indIco a b, indIco c d⟫_ℝ = max (min b d - max a c) 0 := by
  rw [indIco,indIco,L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    (μ := volume) (s := Set.Ico a b) (t := Set.Ico c d)
    measurableSet_Ico measurableSet_Ico measure_Ico_lt_top.ne measure_Ico_lt_top.ne,
    Set.Ico_inter_Ico,Real.volume_real_Ico]

theorem mean_inner (N : ℝ) (x : H) (u : ℝ) : mean N x u = ⟪x, interval N u⟫_ℝ := by
  rw [mean,interval,real_inner_smul_right,real_inner_comm,indIco,
    L2.inner_indicatorConstLp_one]

/-- The overlap formula is continuous even when either interval becomes empty. -/
theorem continuous_indIco : Continuous (fun p : ℝ × ℝ => indIco p.1 p.2) := by
  rw [continuous_iff_continuous_dist]
  simp only [dist_eq_norm,norm_eq_sqrt_real_inner,inner_sub_left,inner_sub_right,indIco_inner]
  fun_prop

theorem indIco_continuous (a b : ℝ) :
    Continuous (fun u : ℝ => indIco (u+a) (u+b)) :=
  continuous_indIco.comp ((continuous_id.add continuous_const).prodMk
    (continuous_id.add continuous_const))

theorem interval_continuous (N : ℝ) : Continuous (interval N) :=
  (continuous_const (y := N)).smul (continuous_indIco.comp
    (continuous_id.prodMk (continuous_id.add (continuous_const (y := 1/N)))))

theorem mean_continuous (N : ℝ) (x : H) : Continuous (mean N x) := by
  change Continuous (fun u => mean N x u)
  simp_rw [mean_inner]
  exact continuous_const.inner (interval_continuous N)

end Gap
