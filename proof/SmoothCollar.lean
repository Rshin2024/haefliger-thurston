import SmoothRegion
/-! Explicit smooth cutoff data. -/
noncomputable section
open Metric Filter Topology HaefligerThurston.Sharp
open scoped ContDiff
namespace HaefligerThurston.Smooth
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def bump (r R : ℝ) (h : 0 < r) (hr : r < R) : ContDiffBump (0:Space ι) :=
  ⟨r,R,h,hr⟩

def strip {r R : ℝ} (h : 0 < r) (hr : r < R) : Fun ι :=
  ⟨(fun x => bump (ι:=ι) r R h hr x), (bump (ι:=ι) r R h hr).contDiff (n:=⊤)⟩

omit [DecidableEq ι] in
lemma strip_one {r R : ℝ} (h : 0 < r) (hr : r < R) {x : Space ι} (hx : dist x 0 ≤ r) :
    value x (strip h hr) = 1 := (bump r R h hr).one_of_mem_closedBall hx

omit [DecidableEq ι] in
lemma strip_zero {r R : ℝ} (h : 0 < r) (hr : r < R) {x : Space ι} (hx : R ≤ dist x 0) :
    value x (strip h hr) = 0 := (bump r R h hr).zero_of_le_dist hx

def mult (f : Fun ι) : (ι → Fun ι) →ₗ[ℚ] (ι → Fun ι) where
  toFun v := f • v
  map_add' := smul_add f
  map_smul' r v := smul_comm f r v

omit [DecidableEq ι] in
lemma eval_mult (f : Fun ι) (v : ι → Fun ι) (i : ι) (x : Space ι) :
    value x (mult f v i) = value x f * value x (v i) := rfl

omit [DecidableEq ι] in
lemma cutoff_eq {r R : ℝ} (h : 0 < r) (hr : r < R)
    (v : ι → Fun ι) (i : ι) {x : Space ι} (hx : dist x 0 < r) :
    (mult (strip h hr) v i).val =ᶠ[𝓝 x] (v i).val := by
  have e : ∀ᶠ y in 𝓝 x, dist y 0 < r :=
    (continuous_id.dist continuous_const).continuousAt.eventually (gt_mem_nhds hx)
  filter_upwards [e] with y hy
  change value y (mult _ v i) = value y (v i)
  rw [eval_mult,strip_one h hr hy.le,one_mul]

def collar (ι : Type) [Fintype ι] [DecidableEq ι] {r R : ℝ} (hr : 0 < r) (h : r < R) :
    Collar (chart ι) (onBall ι r) (onBall ι R) := by
  let t := (r+R)/2
  have ht : r<t := by unfold t;linarith
  have tt : t<R := by unfold t;linarith
  let u := strip (ι:=ι) (hr.trans ht) tt
  refine ⟨region _ _,region _ _,?_,mult u,?_,?_,?_⟩
  · intro v hv i x hx
    exact out hv _ (h.trans hx)
  · intro v i x hx
    rw [eval_mult,show value x u=0 from strip_zero _ _ hx.le,zero_mul]
  · intro v hv
    funext i
    apply Subtype.ext;funext x
    change value x (mult u v i) = value x (v i)
    rw [eval_mult]
    by_cases hx : r < dist x 0
    · rw [out hv i hx,mul_zero]
    · rw [show value x u=1 from strip_one _ _ ((le_of_not_gt hx).trans ht.le),one_mul]
  · intro P X hx
    funext i
    apply Subtype.ext;funext x
    change value x (vfBracket (chart ι) (mult u P) X i) = value x (vfBracket (chart ι) P X i)
    by_cases hxr : r < dist x 0
    · exact (out ((region ι r).mixed _ X hx) i hxr).trans
        (out ((region ι r).mixed _ X hx) i hxr).symm
    have hxt := (le_of_not_gt hxr).trans_lt ht
    have per (j : ι) : value x (mult u P j) = value x (P j) := by
      rw [eval_mult,show value x u=1 from strip_one _ _ hxt.le,one_mul]
    have de (j : ι) :
        value x ((chart ι).d j (mult u P i)) = value x ((chart ι).d j (P i)) :=
      partial_eq (cutoff_eq (hr.trans ht) tt P i hxt)
    simp only [local_bracket,per,de]

end HaefligerThurston.Smooth
