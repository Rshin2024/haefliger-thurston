import Orbit.QAction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The exceptional height has arbitrarily small measure

Above a positive lower cutoff the square is integrable exactly because
the exponent 2d/n is greater than one. -/
noncomputable section
namespace HTOrbit
open MeasureTheory Set
open scoped ENNReal
variable {d : Shape} {G : Type} [Group G] {F : Fin d.p → G} {flatG : G → Prop}

namespace Profile
variable (P : Profile d G F flatG)

lemma exceptional (ε : ℝ) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ P.measure (univ ×ˢ Iic t) ≤ ENNReal.ofReal ε := by
  let A := P.μ.real univ
  have ha : 0 ≤ A := measureReal_nonneg
  let t := ε / (A+1)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t,ht,?_⟩
  rw [measure,Measure.prod_prod,Measure.restrict_apply measurableSet_Iic,
    inter_comm, Ioi_inter_Iic, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_toReal (measure_ne_top P.μ univ)]
  change ENNReal.ofReal A * ENNReal.ofReal t ≤ _
  rw [← ENNReal.ofReal_mul ha]
  apply ENNReal.ofReal_le_ofReal
  have e : t * (A+1) = ε := div_mul_cancel₀ ε (by positivity)
  nlinarith

lemma exponent_lt (d : Shape) : (exponent d)* (↑(2:ℕ) : ℝ) < -1 := by
  have hn : 0 < (d.n:ℝ) := by exact_mod_cast d.hn
  have hd : (d.n:ℝ) < 2*d.d := by exact_mod_cast d.low
  unfold exponent
  rw [neg_mul,neg_lt_neg_iff,div_mul_eq_mul_div, lt_div_iff₀ hn]
  norm_num only [Nat.cast_ofNat,one_mul]
  linarith only [hd]

lemma low_height (d : Shape) {t : ℝ} (ht : 0 < t) :
    Integrable ((Ioi t).indicator (fun x => (height d x)^2))
      (volume.restrict (Ioi 0)) := by
  suffices h : IntegrableOn (fun x => (height d x)^2) (Ioi t) volume from
    (h.integrable_indicator measurableSet_Ioi).integrableOn
  apply (integrableOn_Ioi_rpow_of_lt (exponent_lt d) ht).congr_fun _ measurableSet_Ioi
  intro x hx
  exact Real.rpow_mul_natCast (ht.trans hx).le (exponent d) 2

end Profile
end HTOrbit
