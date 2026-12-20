import Orbit.QLow
import Orbit.QRegion

/-! The projection argument needs finite energy up to a small exceptional
set and finite pointwise norms of rows on that exceptional set. -/
noncomputable section
namespace HTOrbit
open MeasureTheory Set
open scoped ENNReal
variable {d : Shape} {G : Type} [Group G] {F : Fin d.p → G} {flatG : G → Prop}

namespace Profile
variable (P : Profile d G F flatG)

theorem K_meas (j : G × Fin d.p × Ind d) (a : G) :
    Measurable (fun z => P.K j z a) :=
  (measurable_snd.pow_const (exponent d)).mul
    ((P.V_meas j.1 j.2.1 a j.2.2).comp measurable_fst)

lemma row_control (j : G × Fin d.p × Ind d) :
    ∃ w : P.Y → ℝ, Integrable w P.μ ∧
      ∀ z : P.X, ∀ D : Finset G, P.space.ValidFin z D →
        (∑ a ∈ D, (P.K j z a)^2) ≤ w z.1 * (height d z.2)^2 := by
  obtain ⟨w,hw,h⟩ := P.energy j.1 j.2.1 j.2.2
  refine ⟨w,hw,fun z D hD => ?_⟩
  simp only [K,mul_pow,← Finset.mul_sum]
  rw [mul_comm (w z.1)]
  exact mul_le_mul_of_nonneg_left (h _ D hD) (sq_nonneg _)

theorem rows : V.Rows P.space P.K where
  meas := P.K_meas
  tied := by
    intro j x a b h
    unfold K
    rw [P.V_tie j.1 j.2.1 (y := (x:P.X).1) (a := a) (b := b) h]
  bound := by
    intro j z
    obtain ⟨w,_,he⟩ := P.row_control j
    exact ⟨_,he z⟩
  low := by
    intro j ε he
    obtain ⟨w,hw,h⟩ := P.row_control j
    obtain ⟨t,ht,hm⟩ := P.exceptional ε he
    refine ⟨univ ×ˢ Iic t, MeasurableSet.univ.prod measurableSet_Iic, hm, _,
      hw.mul_prod (low_height d ht), ?_⟩
    intro x hx D hD
    have hz : (x:P.X).2 ∈ Ioi t := by
      change t < (x:P.X).2
      exact lt_of_not_ge (fun hle => hx ⟨mem_univ _,hle⟩)
    rw [Set.indicator_of_mem hz]
    exact h x D hD

#print axioms rows
#print axioms region_bounds
#print axioms space

end Profile
end HTOrbit
