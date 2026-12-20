import Orbit.QAction

/-! A finite positive part of the space on which the diagonal witness
coefficient stays uniformly positive. -/
noncomputable section
namespace HTOrbit
open MeasureTheory Set
open scoped ENNReal
variable {d : Shape} {G : Type} [Group G] {F : Fin d.p → G} {flatG : G → Prop}

namespace Profile
variable (P : Profile d G F flatG)

lemma measure_rectangle (s : Set P.Y) :
    P.measure (s ×ˢ Icc (1:ℝ) 2) = P.μ s := by
  rw [measure, Measure.prod_prod, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (show Icc (1:ℝ) 2 ⊆ Ioi (0:ℝ) from
      fun _ hx => lt_of_lt_of_le zero_lt_one hx.1), Real.volume_Icc]
  norm_num

lemma coeff_meas : Measurable P.coeff :=
  (measurable_snd.pow_const (exponent d)).mul (P.b_meas.comp measurable_fst)

lemma region_meas (c : ℝ) : MeasurableSet (P.region c) :=
  (measurableSet_le measurable_const P.coeff_meas).inter
    (measurable_snd measurableSet_Icc)

lemma exp_neg (d : Shape) : exponent d < 0 := by
  have hd : 0 < (d.d:ℝ) := by exact_mod_cast d.hd
  have hn : 0 < (d.n:ℝ) := by exact_mod_cast d.hn
  exact neg_lt_zero.mpr (div_pos hd hn)

theorem region_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ MeasurableSet (P.region c) ∧
    0 < P.measure (P.region c) ∧ P.measure (P.region c) < ∞ ∧
    ∀ z ∈ P.region c, 0 < z.2 ∧ c ≤ P.coeff z ∧ P.coeff z ≤ C := by
  obtain ⟨u,C,hu,hC,hm,hb⟩ := P.b_bounds
  have h2 : 0 < height d 2 := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨height d 2*u,C,mul_pos h2 hu,hC,P.region_meas _,?_,?_,?_⟩
  · rw [← P.measure_rectangle] at hm
    refine hm.trans_le (measure_mono ?_)
    intro z hz
    have ht : 0 < z.2 := zero_lt_one.trans_le hz.2.1
    exact ⟨mul_le_mul (Real.rpow_le_rpow_of_nonpos ht hz.2.2 (exp_neg d).le) hz.1
      hu.le (Real.rpow_nonneg ht.le _),hz.2⟩
  · have hv : P.measure (univ ×ˢ Icc (1:ℝ) 2) < ∞ := by
      rw [P.measure_rectangle]
      exact measure_lt_top _ _
    have hsub : P.region (height d 2*u) ⊆ univ ×ˢ Icc (1:ℝ) 2 :=
      fun _ hz => ⟨mem_univ _,hz.2⟩
    exact lt_of_le_of_lt (measure_mono hsub) hv
  · intro z hz
    have ht : 0 < z.2 := zero_lt_one.trans_le hz.2.1
    have ha : height d z.2 ≤ 1 := by
      simpa [height] using Real.rpow_le_rpow_of_nonpos zero_lt_one hz.2.1 (exp_neg d).le
    refine ⟨ht,hz.1,?_⟩
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb z.1))
      (Real.rpow_nonneg ht.le (exponent d))).trans
        (mul_le_of_le_one_left hC.le ha)

end Profile
end HTOrbit
