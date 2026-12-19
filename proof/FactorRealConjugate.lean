import FactorRealSuffix

/-!
# Exact affine conjugation on every supported suffix

Only the affine action on the radius-two ball is used. Consequently the
conjugation cost on the homogeneous norm is independent of the order.
-/

noncomputable section
namespace HaefligerThurston.Factor
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Concrete
open scoped ContDiff

namespace Coordinates
variable {I : Type*} [Fintype I] [DecidableEq I] (μ : Measure (Space I))
  {f : Space I → Space I}

lemma components_scale (hf : ContDiff ℝ ∞ f) (t : ℝ) (r : ℕ) (x : Space I) :
    components I (t • f) r x = t • components I f r x := by
  apply PiLp.ext
  intro v
  have h : ContDiff ℝ ∞ (t • f) := hf.const_smul t
  rw [components_apply h,PiLp.smul_apply,components_apply hf,Partitions.scale_top t hf]

lemma order_scale (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 ≤ t) (r : ℕ) :
    orderNorm μ r (t • f) = t * orderNorm μ r f := by
  unfold orderNorm
  simp_rw [components_scale hf,norm_smul,Real.norm_of_nonneg ht,mul_pow]
  rw [integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht]

lemma affine_array (hf : ContDiff ℝ ∞ f) {δ : ℝ} (hd : 0 ≤ δ)
    (p : Space I) (r : ℕ) (x : Space I) :
    components I (f ∘ (affine hd p).symm) r x =
    ((1+δ)⁻¹)^r • components I f r ((affine hd p).symm x) := by
  let T : Space I → Space I := (affine hd p).symm
  have ht : ContDiff ℝ ∞ T := (contDiff_id.add contDiff_const).const_smul (1+δ)⁻¹
  have he : f ∘ T = fun z => (fun u => f ((1+δ)⁻¹ • u)) (z + (4*δ) • p) := rfl
  change components I (f ∘ T) r x = _
  rw [components_eq (hf.comp ht),components_eq hf,Function.comp_apply,he,
    iteratedFDeriv_comp_add_right (𝕜:=ℝ) (f:=fun u : Space I => f ((1+δ)⁻¹ • u)) r _ x,
    iteratedFDeriv_comp_const_smul ((1+δ)⁻¹) (i:=r) (hf.of_le (by simp))]
  exact map_smul (arrayOp I r) _ _

variable [μ.IsAddHaarMeasure]

lemma affine_order (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) {δ : ℝ}
    (hd : 0 ≤ δ) (hu : δ ≤ 1) (p : Space I) (r : ℕ) :
    orderNorm μ r (f ∘ (affine hd p).symm) ≤
      Real.sqrt ((2:ℝ)^Module.finrank ℝ (Space I)) * orderNorm μ r f := by
  let T := (affine hd p).symm
  have hi : ContDiff ℝ ∞ (⇑T.symm) :=
    (contDiff_id.const_smul (1+δ)).sub contDiff_const
  have hj (x : Space I) : |(fderiv ℝ T.symm x).det| ≤ (2:ℝ)^Module.finrank ℝ (Space I) :=
    det_bound μ _ (((affine_lip hd p).1.deriv x).trans (by linarith))
  have h := pull_size μ hf hk hi hj (by positivity) r
  apply le_trans _ h
  apply Real.sqrt_le_sqrt
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (square_integrable ((components_smooth hf r).continuous.comp T.continuous)
      ((component_compact hk r).comp_homeomorph T))
  apply Filter.Eventually.of_forall
  intro x
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [affine_array hf hd,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ((1+δ)⁻¹)^r)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith)))

end Coordinates

namespace Geometry.Data

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {a : Atlas (Space I)} {δ η ε : ℝ} {g : Space I → Space I} (b : Data a δ η ε g)
  {L : Fin a.m → Disk (Space I)} {v : Disk (Space I)}

omit [DecidableEq I] in
lemma disk_fixed_outside (h : WithinTwo (displacement v)) (x : Space I) (hx : 2 < ‖x‖) :
    v • x = x := sub_eq_zero.mp (h x hx)

omit [DecidableEq I] in
lemma disk_preserves (h : WithinTwo (displacement v)) (x : Space I) (hx : ‖x‖ ≤ 2) :
    ‖v • x‖ ≤ 2 := by
  by_contra! he
  have eq : v • x = x := MulAction.injective v (disk_fixed_outside h _ he)
  rw [eq] at he
  exact (not_lt.mpr hx he).elim

omit [DecidableEq I] in
lemma conjugate_displacement (h : b.Fits L) (hv : WithinTwo (displacement v)) (i : Fin a.m) :
    displacement (L i * v * (L i)⁻¹) = (1+δ) • (displacement v ∘ b.linInv i) := by
  funext x
  let z := (L i)⁻¹ • x
  let u := b.linInv i x
  have hz : b.A i z = x := by rw [← h]; exact smul_inv_smul _ _
  have hu : expand δ (a.p i) u = x := (affine b.δpos.le (a.p i)).apply_symm_apply _
  rw [displacement_apply,mul_smul,mul_smul,h,Pi.smul_apply,Function.comp_apply,displacement_apply]
  change b.A i (v • z) - x = (1+δ) • (v • u - u)
  by_cases h₀ : ‖u‖ ≤ 2
  · have e : z = u := (b.A i).injective
      (hz.trans ((b.act i u h₀).trans hu).symm)
    rw [e,b.act i _ (disk_preserves hv u h₀),← hu,expand,expand,sub_sub_sub_cancel_right,smul_sub]
  · have h₁ : 2 < ‖z‖ := by
      by_contra! hh
      have e : z = u := (affine b.δpos.le (a.p i)).injective
        (((b.act i z hh).symm.trans hz).trans hu.symm)
      exact h₀ (e ▸ hh)
    rw [disk_fixed_outside hv _ h₁,hz,disk_fixed_outside hv _ (lt_of_not_ge h₀),sub_self,
      sub_self,smul_zero]

def conjugateCost (I : Type) [Fintype I] :=
  2 * Real.sqrt ((2:ℝ) ^ Module.finrank ℝ (Space I))

omit [DecidableEq I] in
lemma conjugateCost_nn : 0 ≤ conjugateCost I := by unfold conjugateCost; positivity

lemma conjugate_order (h : b.Fits L) (hv : WithinTwo (displacement v)) (i : Fin a.m)
    (r : ℕ) : orderNorm μ r (displacement (L i * v * (L i)⁻¹)) ≤
      conjugateCost I * orderNorm μ r (displacement v) := by
  have hd := b.δpos
  have hδ : δ ≤ 1 := by linarith [b.δsmall]
  have hf := displacement_smooth v
  rw [b.conjugate_displacement h hv i,
    order_scale μ (hf.comp (b.linInv_smooth i)) (by positivity),conjugateCost,mul_assoc]
  exact mul_le_mul (by linarith)
    (affine_order μ hf hv.compact hd.le hδ _ _) (order_nn ..) (by norm_num)

end Geometry.Data
end HaefligerThurston.Factor
