import Pair.BRawDefs
import Pair.VPoint

/-! # Simultaneous validity on a conull subset of the initial frequency strip -/
noncomputable section
namespace HTPair.B
open MeasureTheory

variable {G : Type} [Group G] {d : Shape} {P : Dynamics d G}
    {F : Fin d.p → G} {flatG : G → Prop}

theorem point_ae (P : Dynamics d G) {p : P.X → Prop} (hp : ∀ᵐ x ∂P.measure, p x) :
    ∀ᵐ x ∂P.μ.prod (law d), p (P.point x) :=
  ae_of_ae_map P.point_meas.aemeasurable (ae_mono P.point_le hp)

variable (D : Coeffs P F flatG)

def onFreq (y : P.Y) (ξ : E d) : Prop :=
  ∀ h : ξ ∈ window d, LawsAt D y (⟨ξ,h⟩ : Freq d)

def WindowLaws (u : G) (y : P.Y) (ξ : E d) : Prop :=
  onFreq D (P.T u y) ξ

theorem shifted_laws
    (hpres : ∀ g, MeasurePreserving (P.lift g) P.measure P.measure)
    (hL : ∀ u : G, ∀ᵐ x ∂P.measure, WindowLaws D u x.1 x.2)
    (u b : G) : ∀ᵐ x ∂P.measure, onFreq D (P.T u x.1) (P.cov b x.1 x.2) := by
  have he := (hpres b).quasiMeasurePreserving.ae (hL (u*b⁻¹))
  refine he.mono fun x hx => ?_
  have hh : P.T (u*b⁻¹) (P.T b x.1) = P.T u x.1 := by
    rw [← P.T_mul, inv_mul_cancel_right]
  rw [← hh]
  exact hx


theorem good_ae [Countable G]
    (hpres : ∀ g, MeasurePreserving (P.lift g) P.measure P.measure)
    (hK : ∀ j : G × Fin d.p, ∀ᵐ x ∂P.measure, ∀ a : G, D.K j x a = D.Kraw j x a)
    (hL : ∀ u : G, ∀ᵐ x ∂P.measure, WindowLaws D u x.1 x.2) :
    ∀ᵐ x ∂P.μ.prod (law d), GoodAt D x.1 x.2 := by
  have rows (j : G × Fin d.p) (u : G) :
      ∀ᵐ x ∂P.measure, ∀ a, D.K j (P.lift u x) a = D.Kraw j (P.lift u x) a :=
    (hpres u).quasiMeasurePreserving.ae (hK j)
  have rowAll := ae_all_iff.mpr fun j => ae_all_iff.mpr (rows j)
  have termAll := ae_all_iff.mpr fun u => ae_all_iff.mpr (shifted_laws D hpres hL u)
  filter_upwards [point_ae P rowAll, point_ae P termAll] with x h₁ h₂
  exact ⟨h₁,h₂⟩

theorem good_set (h : ∀ᵐ x ∂P.μ.prod (law d), GoodAt D x.1 x.2) :
    ∃ C : Set (P.Y × Freq d), MeasurableSet C ∧
      (∀ᵐ x ∂P.μ.prod (law d), x ∈ C) ∧ ∀ y q, (y,q) ∈ C → GoodAt D y q := by
  obtain ⟨N,hsub,hN,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  refine ⟨Nᶜ,hN.compl,measure_eq_zero_iff_ae_notMem.mp hzero,?_⟩
  intro y q hy
  exact Classical.byContradiction fun he => hy (hsub he)

end HTPair.B
