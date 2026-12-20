import SmoothChart
/-! Support regions on Euclidean space and their smooth cutoff operators. -/
noncomputable section
open Metric Filter Topology HaefligerThurston.Sharp
open scoped ContDiff
namespace HaefligerThurston.Smooth
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def value (x : Space ι) : Fun ι →ₐ[ℚ] ℝ where
  toFun f := f.val x
  map_add' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def onBall (ι : Type) [Fintype ι] (r : ℝ) : Submodule ℚ (ι → Fun ι) where
  carrier := {X | ∀ i x, r < dist x 0 → value x (X i) = 0}
  zero_mem' := by intro i x _; rw [Pi.zero_apply,map_zero]
  add_mem' := by
    intro X Y hx hy i x h
    rw [Pi.add_apply,map_add,hx _ _ h,hy _ _ h,add_zero]
  smul_mem' := by
    intro q X hx i x h
    rw [Pi.smul_apply,map_smul,hx _ _ h,smul_zero]

omit [DecidableEq ι] in
lemma out {r : ℝ} {X : ι → Fun ι} (h : X ∈ onBall ι r)
    (i : ι) {x : Space ι} (hx : r < dist x 0) : value x (X i) = 0 := h i x hx

lemma partial_eq {i : ι} {x : Space ι} {f g : Fun ι} (e : f.val =ᶠ[𝓝 x] g.val) :
    value x ((chart ι).d i f) = value x ((chart ι).d i g) :=
  congrArg (fun z => z (unit i)) (e.fderiv_eq (𝕜:=ℝ))

lemma partial_zero {r : ℝ} {X : ι → Fun ι} (h : X ∈ onBall ι r)
    (i j : ι) {x : Space ι} (hx : r < dist x 0) :
    value x ((chart ι).d i (X j)) = 0 := by
  have e : (X j).val =ᶠ[𝓝 x] (0 : Fun ι).val := by
    have he : ∀ᶠ y in 𝓝 x, r < dist y 0 :=
      (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds hx)
    filter_upwards [he] with y hy
    exact out h j hy
  rw [partial_eq (i:=i) e,map_zero,map_zero]

lemma local_bracket (P X : ι → Fun ι) (j : ι) (x : Space ι) :
    value x (vfBracket (chart ι) P X j) =
      (∑ i, value x (P i) * value x ((chart ι).d i (X j))) -
      ∑ i, value x (X i) * value x ((chart ι).d i (P j)) := by
  simp only [vfBracket,act,map_sub,map_sum,map_mul]

theorem region (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℝ) :
    Region (chart ι) (onBall ι r) where
  mixed := by
    intro P X h j x hx
    rw [local_bracket]
    simp only [partial_zero h _ _ hx,out h _ hx,mul_zero,zero_mul,Finset.sum_const_zero,sub_self]
  axes := by
    intro X h i j k x hx
    unfold axis
    split <;> simp [out h j hx]
  coord := by
    intro X h i j x hx
    rw [Pi.smul_apply,smul_eq_mul,map_mul,out h j hx,mul_zero]

end HaefligerThurston.Smooth
