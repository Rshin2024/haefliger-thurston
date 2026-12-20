import Pair.RBase
import Pair.Frequency
import Mathlib.MeasureTheory.Measure.Prod

/-! Record the terminal frequency without changing the action on marks. -/
noncomputable section
namespace HTPair.R
open MeasureTheory
open scoped ENNReal

variable {d : Shape} {G Y : Type} [Group G] [MeasurableSpace Y]
    {μ : Measure Y}

private theorem fst_ae {P : Y → Prop} (hp : ∀ᵐ y ∂μ, P y) :
    ∀ᵐ x ∂μ.prod (law d), P x.1 :=
  Measure.quasiMeasurePreserving_fst.ae hp

namespace World
variable [TopologicalSpace Y] [BorelSpace Y] [IsFiniteMeasure μ] (w : World d G Y μ)

private theorem prod_change (g : G) (f : Y × Freq d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (w.A g x.1).det * f (w.T g x.1, x.2) ∂μ.prod (law d)) =
      ∫⁻ x, f x ∂μ.prod (law d) := by
  have hJ : Measurable (fun x : Y × Freq d => ENNReal.ofReal (w.A g x.1).det) :=
    ((ContinuousLinearMap.continuous_det.comp (w.A_cont g)).measurable.comp
      measurable_fst).ennreal_ofReal
  have hT : Measurable (fun x : Y × Freq d => (w.T g x.1, x.2)) :=
    ((w.T_cont g).measurable.comp measurable_fst).prodMk measurable_snd
  have hm : Measurable (fun x : Y × Freq d =>
      ENNReal.ofReal (w.A g x.1).det * f (w.T g x.1, x.2)) :=
    hJ.mul (hf.comp hT)
  rw [lintegral_prod_symm' _ hm, lintegral_prod_symm' _ hf]
  exact lintegral_congr fun q => w.change g (fun y => f (y,q)) (hf.comp measurable_prodMk_right)

/-- A product with the probability law of the frequency. The second coordinate is fixed. -/
def prod : World d G (Y × Freq d) (μ.prod (law d)) where
  T g x := (w.T g x.1, x.2)
  T_one x := Prod.ext (w.T_one x.1) rfl
  T_mul g h x := Prod.ext (w.T_mul g h x.1) rfl
  T_cont g := ((w.T_cont g).comp continuous_fst).prodMk continuous_snd
  A g x := w.A g x.1
  A_cont g := (w.A_cont g).comp continuous_fst
  A_pos g := fst_ae (w.A_pos g)
  A_mul g h := fst_ae (w.A_mul g h)
  A_one := fst_ae w.A_one
  A_bound g := by
    obtain ⟨C, hC, hb⟩ := w.A_bound g
    exact ⟨C, hC, fst_ae hb⟩
  change := w.prod_change
  tie x := w.tie x.1
  tie_meas a b := measurable_fst (w.tie_meas a b)
  tie_equiv := fst_ae w.tie_equiv
  tie_left g a b := fst_ae (w.tie_left g a b)
  tie_shift g a b := fst_ae (w.tie_shift g a b)
  tie_T a b := by
    filter_upwards [fst_ae (d := d) (w.tie_T a b)] with x hx
    exact fun h => Prod.ext (hx h) rfl
  tie_A a b := fst_ae (w.tie_A a b)
  tag a b := ⟨fun x => w.tag a b x.1, (w.tag a b).continuous.comp continuous_fst⟩
  tag_eq a b := fst_ae (w.tag_eq a b)
  weight a := ⟨fun x => w.weight a x.1, (w.weight a).continuous.comp continuous_fst⟩
  bound := by
    obtain ⟨C, hC, hb⟩ := w.bound
    exact ⟨C, hC, fun a => fst_ae (hb a)⟩
  b_bounds := by
    obtain ⟨c, C, hc, hC, hmass, hb⟩ := w.b_bounds
    refine ⟨c, C, hc, hC, ?_, fun x => hb x.1⟩
    change 0 < μ.prod (law d) (Prod.fst ⁻¹' {y | c ≤ w.weight 1 y})
    rw [← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]
    exact hmass

end World
end HTPair.R
