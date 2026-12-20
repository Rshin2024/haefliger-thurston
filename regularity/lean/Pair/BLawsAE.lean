import Pair.BRawDefs
import Pair.RConull

/-! Simultaneous scalar coefficient laws after a spatial change of anchor. -/

namespace HTPair.B
open MeasureTheory

variable {d : Shape} {G : Type} [Group G] {P : Dynamics d G}
  {F : Fin d.p → G} {flatG : G → Prop}

private theorem shift_quasi (P : Dynamics d G) (u : G) :
    Measure.QuasiMeasurePreserving (P.T u) P.μ P.μ := by
  refine ⟨P.T_meas u, Measure.AbsolutelyContinuous.mk ?_⟩
  intro N hN hz
  rw [Measure.map_apply (P.T_meas u) hN, measure_eq_zero_iff_ae_notMem]
  exact R.ae_pullback (P := fun y => y ∉ N) (P.T_meas u) (P.det_meas u)
    (ae_of_all _ (P.A_pos u)) (P.change u) (measure_eq_zero_iff_ae_notMem.mp hz)

theorem laws_ae [Countable G] (D : Coeffs P F flatG) (u : G) :
    ∀ᵐ x ∂P.μ.prod (law d), LawsAt D (P.T u x.1) x.2 := by
  have shift := MeasureTheory.QuasiMeasurePreserving.prodMap
    (shift_quasi P u) (Measure.QuasiMeasurePreserving.id (law d))
  apply shift.ae (p := fun x => LawsAt D x.1 x.2)
  have ht : ∀ᵐ x ∂P.μ.prod (law d), ∀ g i a b, P.tie x.1 a b →
      D.V g i x.1 a x.2 = D.V g i x.1 b x.2 :=
    ae_all_iff.mpr fun g => ae_all_iff.mpr fun i =>
      ae_all_iff.mpr fun a => ae_all_iff.mpr (D.V_tie g i a)
  have hm : ∀ᵐ x ∂P.μ.prod (law d), ∀ g h i a, D.V (g*h) i x.1 a x.2 =
      D.V h i x.1 a x.2 + D.V g i (P.T h x.1) (a*h⁻¹) x.2 :=
    ae_all_iff.mpr fun g => ae_all_iff.mpr fun h =>
      ae_all_iff.mpr fun i => ae_all_iff.mpr (D.V_mul g h i)
  have hz : ∀ᵐ x ∂P.μ.prod (law d), ∀ g, flatG g → ∀ i a, D.V g i x.1 a x.2 = 0 :=
    ae_all_iff.mpr fun g => ae_all_iff.mpr fun hg =>
      ae_all_iff.mpr fun i => ae_all_iff.mpr (D.V_flat g hg i)
  have hh : ∀ᵐ x ∂P.μ.prod (law d), ∀ i j a, i = j → P.tie x.1 a 1 →
      D.V (F i) j x.1 a x.2 = P.b x.1 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (D.hit i j)
  have hn : ∀ᵐ x ∂P.μ.prod (law d), ∀ i j a, ¬ (i = j ∧ P.tie x.1 a 1) →
      D.V (F i) j x.1 a x.2 = 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (D.miss i j)
  filter_upwards [ht, hm, hz, hh, hn] with x tied lawAt zero hit miss
  exact ⟨tied, lawAt, zero, hit, miss⟩

end HTPair.B
