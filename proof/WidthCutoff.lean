import WidthProfile
/-! The explicit cutoff in the algebra of width-controlled coefficients. -/
noncomputable section
namespace HaefligerThurston.Width
open HaefligerThurston.Jets
open Metric Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {s t : ℝ}

lemma rad_one (h : 0 ≤ s) (p : Param) : 1 ≤ rad s p :=
  le_add_of_nonneg_right (mul_nonneg h p.property.1.le)

lemma cutoff_one (hs : 0 ≤ s) (h : s < t) (p : Param) (x : Smooth.Space ι)
    (hx : dist x 0 ≤ rad s p) : ev p x (cutoff ι h).val = 1 := by
  change Real.smoothTransition (ev p x (phase ι s t)) = 1
  apply Real.smoothTransition.one_of_one_le
  rw [eval_phase, le_div_iff₀ (mul_pos (sub_pos.mpr h) p.property.1),one_mul]
  rw [dist_zero_right] at hx
  have e : ‖x‖^2 ≤ rad s p ^2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have a : rad t p - rad s p = (t-s)*p.val := by unfold rad;ring
  have b := mul_le_mul_of_nonneg_left (show 1 ≤ rad t p + rad s p by
    linarith [rad_one hs p,rad_one (hs.trans h.le) p]) (show 0 ≤ (t-s)*p.val from
      mul_nonneg (sub_nonneg.mpr h.le) p.property.1.le)
  rw [←a] at b ⊢
  nlinarith

lemma cutoff_zero (hs : 0 ≤ s) (h : s < t) (p : Param) (x : Smooth.Space ι)
    (hx : rad t p ≤ dist x 0) : ev p x (cutoff ι h).val = 0 := by
  change Real.smoothTransition (ev p x (phase ι s t)) = 0
  apply Real.smoothTransition.zero_of_nonpos
  rw [eval_phase,div_le_iff₀ (mul_pos (sub_pos.mpr h) p.property.1),zero_mul,sub_nonpos]
  rw [dist_zero_right] at hx
  exact pow_le_pow_left₀ (zero_le_one.trans (rad_one (hs.trans h.le) _)) hx 2

def ideal (ι : Type) [Fintype ι] [DecidableEq ι] (s : ℝ) : Ideal (Ring ι) :=
  Ideal.comap (moderate ι).val (fiberIdeal fun p : Param => Smooth.ideal ι (rad s p))

lemma stable (ι : Type) [Fintype ι] [DecidableEq ι] (s : ℝ) :
    Stable (chart ι) (ideal ι s) :=
  fun i f hf p => Smooth.stable ι (rad s p) i (f.val p) (hf p)

def plateau (ι : Type) [Fintype ι] [DecidableEq ι] (hs : 0 ≤ s) (h : s<t) :
    Plateau (A:=Ring ι) (ideal ι s) (ideal ι t) where
  u := cutoff ι h
  outer p x hx := cutoff_zero hs h p x hx.le
  inner := by
    intro f hf
    apply Subtype.ext;funext p
    apply Subtype.ext;funext x
    change ev p x (cutoff ι h).val * ev p x f.val = ev p x f.val
    by_cases hx : dist x 0 ≤ rad s p
    · rw [cutoff_one hs h p x hx,one_mul]
    · have e : ev p x f.val = 0 := hf p x (lt_of_not_ge hx)
      rw [e,mul_zero]

end HaefligerThurston.Width
