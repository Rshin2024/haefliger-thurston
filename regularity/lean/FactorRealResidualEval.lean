import FactorRealResidualMaps

/-!
# Pointwise continuity and two identities for the residual

The evaluation of each fixed source vector field is continuous. The
uniform inverse Lipschitz bound suffices to pass this property through
the varying inverse in G = R⁻¹H.
-/

noncomputable section
namespace HaefligerThurston.Factor
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Word
open scoped ContDiff NNReal

namespace Coordinates

variable {I : Type*} [Fintype I] [DecidableEq I] {f g : Space I → Space I}
  {T : Space I ≃ₜ Space I}

omit [DecidableEq I] in
lemma SmallMap.inverse_lip (h : SmallMap T f) : Lip (⇑T.symm) 2 := by
  have hl := lipschitzWith_of_nnnorm_fderiv_le (C := ⟨2,by norm_num⟩)
    (h.inverse.differentiable (by simp)) (fun x => (NNReal.coe_le_coe).mp (h.speeds x).2)
  exact ⟨by norm_num,hl.dist_le_mul⟩

lemma order_sub (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport f)
    (hl : HasCompactSupport g) (r : ℕ) :
    orderNorm μ r (f-g) ≤ orderNorm μ r f + orderNorm μ r g := by
  rw [sub_eq_add_neg]
  exact (order_add μ (g:=-g) hg.neg hf hl.neg hk r).trans_eq (by rw [order_neg μ hg])

end Coordinates

namespace Concrete.Input.Small

variable {I : Type} [Fintype I] [DecidableEq I] {μ : Measure (Space I)} [μ.IsAddHaarMeasure]
  {s : ℕ} {L : ℕ → ℝ} {δ β : ℝ} {h : Jet I}
  {z : Input μ s L} (H : z.Small δ β) (w : Approx μ s δ β L)
include H

lemma raw_map (hh : h ∈ onBall μ s β) :
    SmallMap (asHomeo (w.R h)) (displacement (w.R h)) :=
  z.c.chart _ (H.raw_tight w hh) ((H.raw_cap w hh).trans (H.pow4.trans (by norm_num)))

variable [Nonempty I]

lemma G_map (hh : h ∈ onBall μ s β) :
    SmallMap (asHomeo (w.G h)) (displacement (w.G h)) :=
  z.c.chart _ (H.G_tight w hh) ((H.G_cap w hh).trans (H.pow4.trans (by norm_num)))

lemma residual_eval (x : Space I) :
    ContinuousOn (fun h => w.residual h x) (onBall μ s β) := by
  let S := onBall μ s β
  let T := fun v => asHomeo (w.R v)
  have hi (v) (hv : v ∈ S) : Lip (⇑(T v).symm) 2 := (H.raw_map w hv).inverse_lip
  have ht (y : Space I) : ContinuousOn (fun v => T v y) S := w.continuous y
  have hv : ContinuousOn (fun v : Jet I => source v • x) S := by
    have he : Continuous (fun v : Jet I => field v x) :=
      (continuous_apply x).comp continuous_field
    apply (continuousOn_const (c:=x) |>.add he.continuousOn).congr
    intro v hy
    change source v • x = x + field v x
    rw [smul_eq,H.source_valid hy]
  have hg := moving_eval (T:=fun v => ⇑(T v).symm) hi (inverse_eval hi ht) hv
  apply (hg.sub (continuousOn_const (c:=x))).congr
  intro v hy
  change w.residual v x = _
  rw [w.residual_on hy]
  rfl

lemma residual_identity (hh : h ∈ onBall μ s β) :
    displacement (w.G h) = field h - displacement (w.R h) ∘ asHomeo (w.G h) := by
  funext x
  have he := w.G_action h x
  rw [Pi.sub_apply,Function.comp_apply,asHomeo_apply,displacement_apply (w.R h),he,
    ← H.source_valid hh,displacement_apply,displacement_apply]
  abel

lemma residual_difference (hh : h ∈ onBall μ s β) :
    w.residual h = (field h - displacement (w.R h)) -
      (displacement (w.R h) ∘ asHomeo (w.G h) - displacement (w.R h)) := by
  rw [w.residual_on hh,H.residual_identity w hh]
  abel

lemma residual_order (hh : h ∈ onBall μ s β) (r : ℕ) :
    orderNorm μ r (w.residual h) ≤ orderNorm μ r (field h - displacement (w.R h)) +
      orderNorm μ r (displacement (w.R h) ∘ asHomeo (w.G h) - displacement (w.R h)) := by
  rw [H.residual_difference w hh]
  have hf := displacement_smooth (w.R h)
  have hk := WithinTwo.compact (H.raw_tight w hh)
  exact order_sub μ ((field_smooth h).sub hf) ((hf.comp (H.G_map w hh).forward).sub hf)
    ((field_unit h).two.compact.sub hk) ((hk.comp_homeomorph _).sub hk) r

end Concrete.Input.Small
end HaefligerThurston.Factor
