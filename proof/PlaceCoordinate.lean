import ShiftBounds
import AssemblyGeometry

/-!
# Reciprocal localization for address charts

The active coordinate is translated in 1/(1−x), which moves the
accumulation point to x=1. At address zero the actual transformation
is the identity. The auxiliary bounded coordinate is used solely for
separation and is extended monotonically to the left of its active range.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Set Real Shifts

def channel (t : ℝ) := if -(1:ℝ)/3 ≤ t then t/(1+t) else -1 + 1/(5/3-t)

lemma channel_active {t : ℝ} (ht : -(1:ℝ)/3 ≤ t) : channel t = t/(1+t) :=
  ite_eq_left ht

lemma channel_left {t : ℝ} (ht : t < -(1:ℝ)/3) : channel t = -1 + 1/(5/3-t) :=
  ite_eq_right ht.not_ge

lemma channel_lower {t : ℝ} (ht : t < -(1:ℝ)/3) : channel t < -1/2 := by
  rw [channel_left ht]
  have hp : 0 < 5/3-t := by linarith
  linarith [(div_lt_iff₀ hp).mpr (by linarith : 1 < 1/2 * (5/3-t))]

lemma channel_upper {t : ℝ} (ht : -(1:ℝ)/3 ≤ t) : -1/2 ≤ channel t := by
  rw [channel_active ht]
  exact (le_div_iff₀ (by linarith : 0 < 1+t)).mpr (by linarith)

lemma channel_strict : StrictMono channel := by
  intro x y h
  rcases lt_or_ge x (-1/3) with hx|hx
  · rcases lt_or_ge y (-1/3) with hy|hy
    · rw [channel_left hx,channel_left hy]
      exact add_lt_add_right (one_div_lt_one_div_of_lt (by linarith) (by linarith)) _
    · exact (channel_lower hx).trans_le (channel_upper hy)
  · have hy := hx.trans h.le
    rw [channel_active hx,channel_active hy]
    exact (div_lt_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)

lemma channel_range (x : ℝ) : |channel x| ≤ 1 := by
  rw [abs_le]
  rcases lt_or_ge x (-1/3) with hx|hx
  · refine ⟨?_,(channel_lower hx).le.trans (by norm_num)⟩
    rw [channel_left hx]
    exact le_add_of_nonneg_right (div_nonneg zero_le_one (by linarith))
  · refine ⟨le_trans (by norm_num) (channel_upper hx),?_⟩
    rw [channel_active hx]
    exact (div_le_iff₀ (by linarith : 0 < 1+x)).mpr (by linarith)

def travel (s x : ℝ) := 1 - rat s (1-x)

lemma travel_zero (x : ℝ) : travel 0 x = x := by simp [travel,rat]

lemma travel_denom {x s : ℝ} (hx : x < 1) (hs : 0 ≤ s) :
    1 ≤ 1+s*(1-x) := le_add_of_nonneg_right (mul_nonneg hs (sub_nonneg.mpr hx.le))

lemma travel_near {x s : ℝ} (hx : |x| < 1) (hs : 0 ≤ s) :
    |travel s x| < 1 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hx
  have hp := travel_denom hr hs
  have hn : 0 < rat s (1-x) := div_pos (by linarith) (by linarith)
  have hb : rat s (1-x) ≤ 1-x := div_le_self (by linarith) hp
  rw [travel,abs_lt]
  constructor <;> linarith

lemma travel_add {x s t : ℝ} (hx : x < 1) (hs : 0 ≤ s) :
    travel t (travel s x) = travel (s+t) x := by
  have hp : 0 < 1+s*(1-x) := zero_lt_one.trans_le (travel_denom hx hs)
  rw [travel,travel,travel,sub_sub_cancel,rat,rat,rat]
  have he : 1 + t*((1-x)/(1+s*(1-x))) = (1+(s+t)*(1-x))/(1+s*(1-x)) := by
    rw [← mul_div_assoc,eq_div_iff hp.ne',add_mul,div_mul_cancel₀ _ hp.ne']
    ring
  rw [he,div_div_div_cancel_right₀ hp.ne']

lemma travel_inverse {x s : ℝ} (hx : x < 1) (hs : 0 ≤ s) :
    travel (-s) (travel s x) = x := by
  rw [travel_add hx hs,add_neg_cancel,travel_zero]

lemma travel_back_denom {x s : ℝ} (hx : x < 1) (hs : 0 ≤ s) :
    1 + (-s) * (1 - travel s x) = (1+s*(1-x))⁻¹ := by
  have hp : 0 < 1+s*(1-x) := zero_lt_one.trans_le (travel_denom hx hs)
  rw [travel,sub_sub_cancel,rat]
  field_simp
  ring

end HaefligerThurston.Placement
