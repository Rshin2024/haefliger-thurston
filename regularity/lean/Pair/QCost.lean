import Pair.QSubst
import Orbit.VIndex

/-! A sum of squared channel coefficients, one for each distinct label. -/
noncomputable section
namespace HTPair
open MeasureTheory Set
open scoped ENNReal
variable {d : Shape} {G : Type} [Group G] {F : Fin d.p → G} {flatG : G → Prop}

namespace Coeffs
variable {P : Dynamics d G} (D : Coeffs P F flatG)

variable [Countable G]
open scoped Classical

def energyAt (j : G × Fin d.p) (a : G) (z : P.Y × Freq d) : ℝ≥0∞ :=
  if P.space.first (P.point z) a then
    ENNReal.ofReal ((‖trans (P.A a z.1) z.2.val‖ ^ d.d * D.V j.1 j.2 z.1 a z.2)^2)
  else 0

lemma energy_meas (j : G × Fin d.p) (a : G) : Measurable (D.energyAt j a) := by
  have hm : MeasurableSet {z : P.Y × Freq d | P.space.first (P.point z) a} :=
    P.point_meas (P.space.first_meas a)
  have ha : Continuous (fun z : P.Y × Freq d => trans (P.A a z.1) z.2.val) := by
    simp_rw [q_trans_adjoint]
    exact (ContinuousLinearMap.adjoint.continuous.comp ((P.A_cont a).comp
      continuous_fst)).clm_apply (continuous_subtype_val.comp continuous_snd)
  exact Measurable.ite hm
    (((ha.measurable.norm.pow_const d.d).mul (D.V_meas j.1 j.2 a)).pow_const
      (2:ℕ)).ennreal_ofReal measurable_const

lemma distinct {z : P.X} {a b : G} (ha : P.space.first z a) (hb : P.space.first z b)
    (he : P.tie z.1 a b) : a = b := by
  let u : P.space.O z := ⟨a,ha⟩
  let v : P.space.O z := ⟨b,hb⟩
  have hu : P.space.rep z u.val = P.space.rep z v.val :=
    (P.space.rep_eq z _ _).mpr he
  have h : u = v := (P.space.rep_val z u).symm.trans (hu.trans (P.space.rep_val z v))
  exact congrArg Subtype.val h

lemma energy_sum (j : G × Fin d.p) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ S : Finset G,
      (∑ a ∈ S, ∫⁻ z, D.energyAt j a z ∂P.μ.prod (law d)) ≤ B := by
  obtain ⟨w,hw,he⟩ := D.energy j.1 j.2
  refine ⟨_,hw.lintegral_lt_top,?_⟩
  intro S
  rw [← lintegral_finsetSum S (fun a _ => D.energy_meas j a)]
  apply lintegral_mono_ae
  filter_upwards [he] with z hz
  let R := S.filter (P.space.first (P.point z))
  have ht : ∀ a ∈ R, ∀ b ∈ R, P.tie z.1 a b → a = b := by
    intro a ha b hb
    exact distinct (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  unfold energyAt
  rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hz R ht)

end Coeffs
end HTPair
