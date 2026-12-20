import HigherRealTorusMetric

/-! Periodization in a single flat chart. A supported function extends
smoothly by zero past the chart boundary. We first cut off arbitrary
inputs so that the resulting operator is everywhere linear. -/

noncomputable section
namespace HaefligerThurston.TorusJets
open Smooth Prefix.Phase Set Metric Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] (b : Frame ι) (c : Space ι)
  {r R : ℝ}

def disk (c : Space ι) (r : ℝ) : Ideal (Fun ι) where
  carrier := {f | ∀ x, r < dist x c → f.val x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f g hf hg z hz
    change f.val z + g.val z = 0
    rw [hf _ hz,hg _ hz,add_zero]
  smul_mem' := by
    intro a f hf z hz
    change a.val z * f.val z = 0
    rw [hf _ hz,mul_zero]

def bump (hr : 0 < r) (h : r < R) : Fun ι :=
  let f : ContDiffBump c := ⟨r,R,hr,h⟩
  ⟨f,f.contDiff⟩

lemma bump_on (hr : 0 < r) (h : r < R) {x : Space ι} (hx : dist x c ≤ r) :
    (bump c hr h).val x = 1 :=
  (show ContDiffBump c from ⟨r,R,hr,h⟩).one_of_mem_closedBall (mem_closedBall.mpr hx)

lemma bump_off (hr : 0 < r) (h : r < R) {x : Space ι} (hx : R ≤ dist x c) :
    (bump c hr h).val x = 0 :=
  (show ContDiffBump c from ⟨r,R,hr,h⟩).zero_of_le_dist hx

def skirt (hr : 0 < r) (h : r < R) : Jets.Plateau (disk c r) (disk c R) where
  u := bump c hr h
  outer := fun x hx => bump_off c hr h hx.le
  inner f hf := by
    apply Subtype.ext
    funext x
    change (bump c hr h).val x * f.val x = f.val x
    rcases le_or_gt (dist x c) r with he|he
    · rw [bump_on c hr h he,one_mul]
    · rw [hf _ he,mul_zero]

lemma disk_stable [DecidableEq ι] (r : ℝ) : Jets.Stable (Smooth.chart ι) (disk c r) := by
  intro i f hf x hx
  have he : f.val =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds hx)] with y hy
    exact hf _ hy
  change fderiv ℝ f.val x (unit i) = 0
  rw [he.fderiv_eq,fderiv_fun_const];rfl

open Classical in
def folded (f : Fun ι) (x : Space ι) : ℝ :=
  if h : dist (π b x) (π b c) < rad b then f.val (lift_dist b h).choose else 0

lemma folded_on (f : Fun ι) {x y : Space ι} (e : π b y = π b x) (hy : dist y c < rad b) :
    folded b c f x = f.val y := by
  have h : dist (π b x) (π b c) < rad b := by rw [← e]; exact (dist_π b _ _).trans_lt hy
  rw [folded,dite_eq_left h]
  exact congrArg f.val (unique_lift b ((lift_dist b h).choose_spec.1.trans e.symm)
    (lift_dist b h).choose_spec.2 hy)

lemma folded_periodic (f : Fun ι) : Periodic b (folded b c f) := by
  intro v x
  unfold folded
  simp only [π_add]

lemma folded_off (f : Fun ι) (hf : f ∈ disk c r) {x : Space ι}
    (hx : r < dist (π b x) (π b c)) : folded b c f x = 0 := by
  unfold folded
  split
  · rename_i h
    apply hf
    have hd := dist_π b (lift_dist b h).choose c
    rw [(lift_dist b h).choose_spec.1] at hd
    exact hx.trans_le hd
  · rfl

lemma folded_smooth (h : r < rad b) (f : Fun ι) (hf : f ∈ disk c r) :
    ContDiff ℝ ∞ (folded b c f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases lt_or_ge (dist (π b x) (π b c)) (rad b) with e|e
  · obtain ⟨y,hy,hd⟩ := lift_dist b e
    let v := y-x
    have he : π b v = 0 := by rw [show v = _ from rfl,map_sub,hy,sub_self]
    have hs : ContDiff ℝ ∞ (fun z => f.val (v+z)) :=
      (smooth f).comp (contDiff_const.add contDiff_id)
    apply hs.contDiffAt.congr_of_eventuallyEq
    have h₀ : dist (v+x) c < rad b := by rw [show v = y-x from rfl,sub_add_cancel];exact hd
    have hw : Continuous (fun z => dist (v+z) c) :=
      (continuous_const.add continuous_id).dist continuous_const
    filter_upwards [hw.continuousAt.eventually (gt_mem_nhds h₀)] with z hz
    exact folded_on b c f (by rw [map_add,he,zero_add]) hz
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have hw := (continuous_π b).dist (continuous_const (y:=π b c))
    filter_upwards [hw.continuousAt.eventually (lt_mem_nhds (h.trans_le e))] with z hz
    exact folded_off b c f hf hz

def mask (hr : 0 < r) (h : r < rad b) :=
  bump c hr (show r < (r+rad b)/2 by linarith)

lemma mask_mem (hr : 0 < r) (h : r < rad b) : mask b c hr h ∈ disk c ((r+rad b)/2) :=
  (skirt c hr (show r < (r+rad b)/2 by linarith)).outer

lemma mask_fix (hr : 0 < r) (h : r < rad b) {f : Fun ι} (hf : f ∈ disk c r) :
    mask b c hr h * f = f :=
  (skirt c hr (show r < (r+rad b)/2 by linarith)).inner f hf

def wrap (hr : 0 < r) (h : r < rad b) : Fun ι →ₗ[ℚ] Fun ι where
  toFun f := ⟨folded b c (mask b c hr h * f),
    folded_smooth b c (by linarith : (r+rad b)/2 < rad b) _
      ((disk c _).mul_mem_right f (mask_mem b c hr h))⟩
  map_add' f g := by
    apply Subtype.ext; funext x
    change folded b c (_ * (f+g)) x = folded b c (_ * f) x + folded b c (_ * g) x
    rw [mul_add]
    unfold folded;split <;> simp
  map_smul' a f := by
    apply Subtype.ext;funext x
    change folded b c (_ * (a • f)) x = a • folded b c (_ * f) x
    rw [mul_smul_comm]
    unfold folded;split <;> simp

lemma wrap_periodic (hr : 0 < r) (h : r < rad b) (f : Fun ι) :
    Periodic b (wrap b c hr h f).val := folded_periodic b c _

lemma wrap_eq (hr : 0 < r) (h : r < rad b) {f : Fun ι} (hf : f ∈ disk c r) :
    (wrap b c hr h f).val = folded b c f := congrArg (folded b c) (mask_fix b c hr h hf)

end HaefligerThurston.TorusJets
