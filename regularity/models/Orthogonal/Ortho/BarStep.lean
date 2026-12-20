import Ortho.BarForm

/-!
# A continuous elementary normalization of one row

The map differs from the identity by a multiple of a single basis
vector. Its eigenvalue along that vector stays strictly positive.
-/
noncomputable section
namespace HaefligerThurston.Geometric.OrthoReduction.Form
open scoped Topology unitInterval RealInnerProductSpace
variable {n : ℕ} {X : Type} [TopologicalSpace X] (b : Form n) (i : Fin n) (s : I)

def length : ℝ := Real.sqrt (b.row (axis i) (axis i))

lemma length_pos : 0 < b.length i :=
  Real.sqrt_pos_of_pos (b.positive _ (axis_ne_zero i))

lemma length_sq : b.length i * b.length i = b.row (axis i) (axis i) :=
  Real.mul_self_sqrt (b.positive _ (axis_ne_zero i)).le

def raw : End n :=
  1 + (s.val • ((b.length i)⁻¹ • b.row (axis i) - innerSL ℝ (axis i))).smulRight (axis i)

lemma raw_apply (x : Model n) :
    b.raw i s x = x + (s.val * ((b.length i)⁻¹ * b.row (axis i) x -
      ⟪axis i,x⟫)) • axis i := rfl

lemma raw_axis :
    b.raw i s (axis i) = ((1-s.val)+s.val * b.length i) • axis i := by
  rw [raw_apply,inner_axis,ite_eq_left rfl,← b.length_sq,inv_mul_cancel_left₀
    (b.length_pos i).ne']
  conv_lhs => lhs; rw [← one_smul ℝ (axis i)]
  rw [← add_smul]
  congr 1
  ring

lemma stretch_pos : 0 < (1-s.val)+s.val * b.length i := by
  rcases s.property.1.eq_or_lt with h|h
  · rw [← h]
    norm_num
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.property.2) (mul_pos h (b.length_pos i))

lemma kernel {x : Model n} (hx : b.raw i s x = 0) : x = 0 := by
  obtain ⟨c,rfl⟩ : ∃ c : ℝ, x = c • axis i := by
    rw [raw_apply] at hx
    exact ⟨_,(eq_neg_of_add_eq_zero_left hx).trans (neg_smul _ _).symm⟩
  rw [map_smul,raw_axis,smul_smul] at hx
  have h := (smul_eq_zero.mp hx).resolve_right (axis_ne_zero i)
  rw [(mul_eq_zero.mp h).resolve_right (b.stretch_pos i s).ne',zero_smul]

lemma raw_unit : IsUnit (b.raw i s) := by
  have h : Function.Injective (b.raw i s) := by
    intro x y e
    apply sub_eq_zero.mp
    exact b.kernel i s (by rw [map_sub,e,sub_self])
  have q : Function.Bijective (b.raw i s).toLinearMap :=
    ⟨h,LinearMap.injective_iff_surjective.mp h⟩
  let f := (LinearEquiv.ofBijective _ q).toContinuousLinearEquiv
  exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ _).symm f,rfl⟩

def step : G n := (b.raw_unit i s).unit

lemma step_val : (b.step i s).val = b.raw i s := (b.raw_unit i s).unit_spec

lemma step_zero : b.step i 0 = 1 := by
  apply Units.ext
  apply ContinuousLinearMap.ext
  intro x
  rw [step_val,raw_apply]
  change x + ((0:ℝ) * _) • axis i = x
  rw [zero_mul,zero_smul,add_zero]

lemma step_standard : (standard n).step i s = 1 := by
  have h : (standard n).length i = 1 := by
    change Real.sqrt ⟪axis i,axis i⟫ = 1
    rw [inner_axis,ite_eq_left rfl,Real.sqrt_one]
  apply Units.ext
  apply ContinuousLinearMap.ext
  intro x
  rw [step_val,raw_apply,h]
  change x + (s.val * ((1:ℝ)⁻¹ * ⟪axis i,x⟫ - ⟪axis i,x⟫)) • axis i = x
  simp

lemma Varies.step {b : X → Form n} (h : Varies b) {t : X → I} (ht : Continuous t)
    (i : Fin n) : Continuous (fun x => (b x).step i (t x)) := by
  apply (Units.isOpenEmbedding_val (R:=End n)).isEmbedding.continuous_iff.mpr
  apply continuous_clm_apply.mpr
  intro y
  have c : Continuous (fun x => (b x).length i) :=
    (h (fun _ => axis i) (fun _ => axis i) continuous_const continuous_const).sqrt
  have d : Continuous (fun x => (b x).length i)⁻¹ :=
    c.inv₀ (fun x => ((b x).length_pos _).ne')
  simp only [Function.comp_apply,step_val,raw_apply]
  exact continuous_const.add ((ht.subtype_val.mul ((d.mul
    (h _ _ continuous_const continuous_const)).sub continuous_const)).smul continuous_const)

end HaefligerThurston.Geometric.OrthoReduction.Form
