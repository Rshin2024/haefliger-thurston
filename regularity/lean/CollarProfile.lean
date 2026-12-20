import RapidGauge
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# A radial collar profile with polynomially controlled inverse slope

The transition is a convex combination of t and R = 1+β/2. Its
coefficient increases below R and decreases above R. It is therefore
monotone without any bound on the slope of the cutoff. Mixing in
β/(2C) times the identity makes the profile a diffeomorphism.
-/

noncomputable section
namespace HaefligerThurston.Collar
open Set Real
open scoped ContDiff

abbrev Param := ↥(Ioc (0:ℝ) 1)
variable {C : ℝ} {b : Param} {x y : ℝ}

def target (b : Param) := 1 + b.val/2
def slope (C : ℝ) (b : Param) := b.val/(2*C)
def rise (b : Param) (x : ℝ) := smoothTransition ((2*b.val⁻¹)*(x-1))
def gate (C : ℝ) (b : Param) (x : ℝ) := rise b x * smoothTransition (C+1-x)
def clip (C : ℝ) (b : Param) (x : ℝ) := x + gate C b x * (target b - x)
def profile (C : ℝ) (b : Param) (x : ℝ) :=
  slope C b * x + (1 - slope C b) * clip C b x

lemma slope_pos (hC : 2 ≤ C) (b : Param) : 0 < slope C b :=
  div_pos b.property.1 (by linarith)

lemma slope_le (hC : 2 ≤ C) (b : Param) : slope C b ≤ 1 :=
  (div_le_iff₀ (show 0 < 2*C by linarith)).mpr (by linarith [b.property.2])

lemma target_le (hC : 2 ≤ C) (b : Param) : target b ≤ C := by
  unfold target
  linarith [b.property.2]

lemma gate_le (C : ℝ) (b : Param) (x : ℝ) : gate C b x ≤ 1 := by
  exact mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
    (smoothTransition.le_one _)

lemma rise_full (h : target b ≤ x) : rise b x = 1 := by
  apply smoothTransition.one_of_one_le
  rw [mul_assoc,← div_eq_inv_mul,← mul_div_assoc]
  have z := b.property.1
  unfold target at h
  apply (le_div_iff₀ z).mpr
  linarith

lemma gate_inner (h : x ≤ C) : gate C b x = rise b x := by
  rw [gate, smoothTransition.one_of_one_le (by linarith : 1 ≤ C+1-x),mul_one]

lemma clip_low (hC : 2 ≤ C) (e : x ≤ y) (h : y ≤ target b) :
    clip C b x ≤ clip C b y := by
  have hy := h.trans (target_le hC b)
  have hxy : gate C b x ≤ gate C b y := by
    rw [gate_inner (e.trans hy),gate_inner hy]
    exact smoothTransition.monotone (mul_le_mul_of_nonneg_left (by linarith : x-1 ≤ y-1)
      (mul_nonneg (by norm_num) (inv_nonneg.mpr b.property.1.le)))
  have ht := mul_le_mul_of_nonneg_right hxy (sub_nonneg.mpr (e.trans h))
  have hk := mul_nonneg (sub_nonneg.mpr (gate_le C b y)) (sub_nonneg.mpr e)
  unfold clip
  nlinarith

lemma clip_high (C : ℝ) (e : x ≤ y) (h : target b ≤ x) :
    clip C b x ≤ clip C b y := by
  have hxy : gate C b y ≤ gate C b x := by
    rw [gate,gate,rise_full h,rise_full (h.trans e),one_mul,one_mul]
    exact smoothTransition.monotone (by linarith)
  have ht := mul_le_mul_of_nonpos_right hxy (sub_nonpos.mpr h)
  have hk := mul_nonneg (sub_nonneg.mpr (gate_le C b y)) (sub_nonneg.mpr e)
  unfold clip
  nlinarith

lemma clip_mono (hC : 2 ≤ C) (b : Param) : Monotone (clip C b) := by
  intro x y e
  rcases le_total y (target b) with h|h
  · exact clip_low hC e h
  rcases le_total (target b) x with k|k
  · exact clip_high _ e k
  · exact (clip_low hC k le_rfl).trans (clip_high _ h le_rfl)

lemma strict (hC : 2 ≤ C) (b : Param) : StrictMono (profile C b) := by
  intro x y h
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (slope_pos hC b))
    (mul_le_mul_of_nonneg_left (clip_mono hC b h.le) (sub_nonneg.mpr (slope_le hC b)))

lemma inner (C : ℝ) (b : Param) (h : x ≤ 1) : profile C b x = x := by
  have e : (2*b.val⁻¹)*(x-1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (inv_nonneg.mpr b.property.1.le))
      (sub_nonpos.mpr h)
  rw [profile,clip,gate,rise,smoothTransition.zero_of_nonpos e]
  ring

lemma outer (b : Param) (h : C+1 ≤ x) : profile C b x = x := by
  rw [profile,clip,gate,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]
  ring

lemma compress (hC : 2 ≤ C) (b : Param) (h : x ≤ C) : profile C b x < 1 + b.val := by
  apply (strict hC b).monotone h |>.trans_lt
  have g : gate C b C = 1 := (gate_inner le_rfl).trans (rise_full (target_le hC b))
  have z := b.property.1
  have p := mul_pos (slope_pos hC b) (show 0 < target b by unfold target;linarith)
  have e : slope C b * C = b.val/2 := by
    rw [slope]
    have h : C ≠ 0 := by linarith
    field_simp
  rw [profile,clip,g]
  unfold target at *
  nlinarith

lemma clip_smooth (C : ℝ) (b : Param) : ContDiff ℝ ∞ (clip C b) := by
  unfold clip gate rise
  fun_prop

lemma profile_smooth (C : ℝ) (b : Param) : ContDiff ℝ ∞ (profile C b) := by
  exact (contDiff_const.mul contDiff_id).add (contDiff_const.mul (clip_smooth C b))

lemma slope_bound (hC : 2 ≤ C) (b : Param) (x : ℝ) :
    slope C b ≤ deriv (profile C b) x := by
  have d := ((hasDerivAt_id' x).const_mul (slope C b)).add
    ((((clip_smooth C b).differentiable (by simp)) x).hasDerivAt.const_mul (1-slope C b))
  change slope C b ≤ deriv ((fun x => slope C b * x) + fun x => (1-slope C b) * clip C b x) x
  rw [d.deriv,mul_one]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (slope_le hC b))
    (clip_mono hC b).deriv_nonneg)

lemma onto (hC : 2 ≤ C) (b : Param) : Function.Surjective (profile C b) := by
  intro y
  rcases le_total y 1 with h|h
  · exact ⟨y,inner C b h⟩
  rcases le_total (C+1) y with k|k
  · exact ⟨y,outer b k⟩
  have e : y ∈ Icc (profile C b 1) (profile C b (C+1)) := by
    rw [inner C b le_rfl,outer b le_rfl]
    exact ⟨h,k⟩
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (by linarith : 1 ≤ C+1)
    (profile_smooth C b).continuous.continuousOn e
  exact ⟨x,hx⟩

def interval (hC : 2 ≤ C) (b : Param) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (strict hC b) (onto hC b)

def back (hC : 2 ≤ C) (b : Param) := (interval hC b).symm.toHomeomorph.toFun

lemma right (hC : 2 ≤ C) (b : Param) (x : ℝ) : profile C b (back hC b x) = x :=
  (interval hC b).apply_symm_apply x

lemma left (hC : 2 ≤ C) (b : Param) (x : ℝ) : back hC b (profile C b x) = x :=
  (interval hC b).symm_apply_apply x

lemma back_inner (hC : 2 ≤ C) (b : Param) (h : x ≤ 1) : back hC b x = x := by
  apply (strict hC b).injective
  rw [right,inner C b h]

lemma back_outer (hC : 2 ≤ C) (b : Param) (h : C+1 ≤ x) : back hC b x = x := by
  apply (strict hC b).injective
  rw [right,outer b h]

lemma back_strict (hC : 2 ≤ C) (b : Param) : StrictMono (back hC b) :=
  (interval hC b).symm.strictMono

lemma profile_deriv (hC : 2 ≤ C) (b : Param) (x : ℝ) : deriv (profile C b) x ≠ 0 :=
  ((slope_pos hC b).trans_le (slope_bound hC b x)).ne'

lemma back_smooth (hC : 2 ≤ C) (b : Param) : ContDiff ℝ ∞ (back hC b) :=
  (interval hC b).toHomeomorph.contDiff_symm_deriv (profile_deriv hC b)
    (fun x => ((profile_smooth C b).differentiable (by simp) x).hasDerivAt)
    (profile_smooth C b)

lemma back_deriv (hC : 2 ≤ C) (b : Param) :
    deriv (back hC b) = (deriv (profile C b) ∘ back hC b)⁻¹ := by
  funext x
  exact ((interval hC b).toHomeomorph.toOpenPartialHomeomorph.hasDerivAt_symm
    (show x ∈ Set.univ from trivial) (profile_deriv hC b (back hC b x))
    ((profile_smooth C b).differentiable (by simp) (back hC b x)).hasDerivAt).deriv

end HaefligerThurston.Collar
