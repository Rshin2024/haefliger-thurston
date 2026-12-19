import CollarInverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth radial compression of Euclidean balls

The actual radial formula only uses the norm away from zero. A fixed
positive smooth radius agrees with the norm from the unit sphere out
and takes values at most one inside. This gives a single global formula
for the map and for its inverse.
-/

noncomputable section
namespace HaefligerThurston.Collar
open Rapid Real Metric Set
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C : ℝ} {x : E} {f g : ℝ → ℝ}

def square (x : E) : ℝ := 1 + smoothTransition (2 * ‖x‖^2 - 1) * (‖x‖^2 - 1)
def radius (x : E) : ℝ := √(square x)

omit [InnerProductSpace ℝ E] in
lemma square_pos (x : E) : 0 < square x := by
  by_cases h : 2*‖x‖^2 ≤ 1
  · rw [square,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),zero_mul,add_zero]
    exact zero_lt_one
  have a := smoothTransition.nonneg (2*‖x‖^2-1)
  have d := smoothTransition.le_one (2*‖x‖^2-1)
  unfold square
  nlinarith [mul_nonneg a (show 0 ≤ ‖x‖^2-1/2 by linarith)]

omit [InnerProductSpace ℝ E] in
lemma radius_pos (x : E) : 0 < radius x := Real.sqrt_pos.mpr (square_pos x)

omit [InnerProductSpace ℝ E] in
lemma radius_inside (hx : ‖x‖ ≤ 1) : radius x ≤ 1 := by
  have hs : ‖x‖^2 ≤ 1 := by nlinarith [norm_nonneg x]
  apply (Real.sqrt_le_iff).mpr
  rw [one_pow,square]
  exact ⟨zero_le_one,add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg _) (sub_nonpos.mpr hs))⟩

omit [InnerProductSpace ℝ E] in
lemma radius_outside (hx : 1 ≤ ‖x‖) : radius x = ‖x‖ := by
  have h : 1 ≤ 2 * ‖x‖^2 - 1 := by nlinarith
  rw [radius,square,smoothTransition.one_of_one_le h,one_mul,add_sub_cancel,Real.sqrt_sq (norm_nonneg _)]

lemma radius_smooth : ContDiff ℝ ∞ (radius : E → ℝ) := by
  have h : ContDiff ℝ ∞ (fun x : E => ‖x‖^2) := contDiff_id.norm_sq ℝ
  have s : ContDiff ℝ ∞ (square : E → ℝ) := contDiff_const.add
    ((smoothTransition.contDiff.comp ((contDiff_const.mul h).sub contDiff_const)).mul
      (h.sub contDiff_const))
  exact s.sqrt (fun x => (square_pos x).ne')

def direction (x : E) := (radius x)⁻¹ • x

lemma direction_smooth : ContDiff ℝ ∞ (direction : E → E) :=
  (radius_smooth.inv (fun x => (radius_pos x).ne')).smul contDiff_id

def radial (f : ℝ → ℝ) (x : E) := f (radius x) • direction x

lemma radial_smooth (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (radial f : E → E) :=
  (h.comp radius_smooth).smul direction_smooth

lemma radial_fixed (x : E) (h : f (radius x) = radius x) : radial f x = x := by
  rw [radial,direction,h,smul_inv_smul₀ (radius_pos x).ne']

lemma radial_core (h : ∀ t ≤ 1, f t = t) (hx : ‖x‖ ≤ 1) : radial f x = x :=
  radial_fixed x (h _ (radius_inside hx))

lemma radial_out (hc : 1 ≤ C) (h : ∀ t ≥ C, f t = t) (hx : C ≤ ‖x‖) : radial f x = x := by
  apply radial_fixed
  rw [radius_outside (hc.trans hx)]
  exact h _ hx

lemma norm_radial (h : ∀ t ≤ 1, f t = t) (hf : StrictMono f) (x : E) :
    ‖radial f x‖ = f ‖x‖ := by
  rcases le_total ‖x‖ 1 with e|e
  · rw [radial_core h e,h _ e]
  have u := (h 1 le_rfl).symm.le.trans (hf.monotone e)
  have v := zero_lt_one.trans_le e
  rw [radial,direction,radius_outside e,norm_smul,norm_smul,Real.norm_of_nonneg
    (zero_le_one.trans u),Real.norm_of_nonneg (inv_nonneg.mpr v.le),inv_mul_cancel₀ v.ne',mul_one]

lemma radial_inverse (h : ∀ t ≤ 1, f t = t) (hf : StrictMono f)
    (k : ∀ t ≤ 1, g t = t) (e : ∀ t, g (f t) = t) (x : E) : radial g (radial f x) = x := by
  rcases le_total ‖x‖ 1 with a|a
  · rw [radial_core h a,radial_core k a]
  have u := (h 1 le_rfl).symm.le.trans (hf.monotone a)
  have v := zero_lt_one.trans_le a
  have w : 1 ≤ ‖radial f x‖ := by rw [norm_radial h hf]; exact u
  rw [radial,direction,radius_outside w,norm_radial h hf,e,radial,direction,
    radius_outside a,inv_smul_smul₀ (zero_lt_one.trans_le u).ne',smul_inv_smul₀ v.ne']

def perm (hC : 2 ≤ C) (b : Param) : Equiv.Perm E where
  toFun := radial (profile C b)
  invFun := radial (back hC b)
  left_inv := radial_inverse (fun _ => inner C b) (strict hC b) (fun _ => back_inner hC b)
    (left hC b)
  right_inv := radial_inverse (fun _ => back_inner hC b) (back_strict hC b) (fun _ => inner C b)
    (right hC b)

def squeeze (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hC : 2 ≤ C) (b : Param) : Diff E :=
  ⟨perm hC b, radial_smooth (profile_smooth _ _), radial_smooth (back_smooth hC _),
    C+1,fun _ hx => radial_out (by linarith : 1 ≤ C+1) (fun _ => outer b) hx.le⟩

lemma support (hC : 2 ≤ C) (b : Param) : Inside (squeeze E hC b).val (C+1) :=
  fun _ hx => radial_out (by linarith : 1 ≤ C+1) (fun _ => outer b) hx.le

lemma fixes (hC : 2 ≤ C) (b : Param) (hx : ‖x‖ ≤ 1) : act (squeeze E hC b) x = x :=
  radial_core (fun _ => inner C b) hx

lemma image (hC : 2 ≤ C) (b : Param) (hx : ‖x‖ ≤ C) :
    ‖act (squeeze E hC b) x‖ < 1+b.val := by
  change ‖radial (profile C b) x‖ < _
  rw [norm_radial (fun _ => inner C b) (strict hC b)]
  exact compress hC b hx

end HaefligerThurston.Collar
