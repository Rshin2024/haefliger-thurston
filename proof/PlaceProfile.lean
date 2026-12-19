import PlaceWindowMove
import AffinePlotRate

/-!
# A smooth compact-time profile for all address translations

Use the pulse parameter u²/4 on 0 ≤ u ≤ 1. This permits a global smooth
extension in u with values in the prescribed coefficient interval.
Multiplying the usual time profile by its reflection localizes the
joint space-time displacement without changing the unit time path.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid Shifts AffinePlot Set Metric Real
open scoped ContDiff

def strength (u : ℝ) := (u * Shifts.f u / 2)^2

lemma strength_smooth : ContDiff ℝ ∞ strength :=
  ((contDiff_id.mul Shifts.f.contDiff).div_const _).pow _

lemma strength_range (u : ℝ) : strength u ∈ Icc (0:ℝ) 1 := by
  refine ⟨sq_nonneg _,?_⟩
  rcases le_or_gt 2 |u| with h|h
  · simp [strength,f_zero h]
  have he : |u * Shifts.f u / 2| ≤ 1 := by
    rw [abs_div,abs_mul,abs_of_nonneg Shifts.f.nonneg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_of_le_one_right (abs_nonneg u) (show Shifts.f u ≤ 1 from Shifts.f.le_one)]
  unfold strength
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) he

lemma strength_at {u : ℝ} (hu : |u| ≤ 1) : strength u = u^2/4 := by
  rw [strength,f_one hu]
  ring

def clock (t : ℝ) := smoothTransition t * smoothTransition (2-t)

lemma clock_smooth : ContDiff ℝ ∞ clock :=
  smoothTransition.contDiff.mul (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

lemma clock_range (t : ℝ) : clock t ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

lemma clock_out {t : ℝ} (ht : 2 ≤ |t|) : clock t = 0 := by
  rcases le_abs.mp ht with h|h
  · rw [clock,smoothTransition.zero_of_nonpos (by linarith : 2-t ≤ 0),mul_zero]
  · rw [clock,smoothTransition.zero_of_nonpos (by linarith : t ≤ 0),zero_mul]

lemma clock_start : clock 0 = 0 := by rw [clock,smoothTransition.zero,zero_mul]
lemma clock_finish : clock 1 = 1 := by norm_num [clock,smoothTransition.one]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {c : ℝ}

def intensity (c : ℝ) (z : ℝ × ℝ) := strength z.1 * clock z.2 * c

lemma intensity_range (hc : c ∈ Icc (0:ℝ) 1) (z : ℝ × ℝ) :
    intensity c z ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (mul_nonneg (strength_range _).1 (clock_range _).1) hc.1,
   mul_le_one₀ (mul_le_one₀ (strength_range _).2 (clock_range _).1 (clock_range _).2) hc.1 hc.2⟩

lemma intensity_smooth (c : ℝ) : ContDiff ℝ ∞ (intensity c) :=
  ((strength_smooth.comp contDiff_fst).mul (clock_smooth.comp contDiff_snd)).mul contDiff_const

def profile (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ℝ) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (m : ℕ) (z : ℝ × ℝ) : Diff (ℝ × E) :=
  pulse E K (intensity_range hc z) ^ m

lemma profile_smooth (K : ℝ) (hc : c ∈ Icc (0:ℝ) 1) (m : ℕ) :
    ContDiff ℝ ∞ (applyFamily (profile E K hc m)) := by
  induction m with
  | zero =>
    convert (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : (ℝ × ℝ) × (ℝ × E) → ℝ × E)) using 1
    funext z
    rw [applyFamily,profile,pow_zero,one_smul]
  | succ m ih =>
    have h := (pulse_joint (E:=E) K (intensity_smooth c) (intensity_range hc)).comp
      (contDiff_fst.prodMk ih)
    convert h using 1
    funext z
    rw [applyFamily,profile,pow_succ',mul_smul]
    rfl

lemma profile_off (K : ℝ) (hc : c ∈ Icc (0:ℝ) 1) (m : ℕ) {z : ℝ × ℝ}
    (hz : intensity c z = 0) : profile E K hc m z = 1 := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  rw [profile,pulse_parameter K (intensity_range hc z) h₀ hz,pulse_zero,one_pow]

lemma profile_support (K : ℝ) (hc : c ∈ Icc (0:ℝ) 1) (m : ℕ) (z : ℝ × ℝ) :
    Inside (profile E K hc m z).val (|K|+5) := by
  induction m with
  | zero => rw [profile,pow_zero];exact fun _ _ => rfl
  | succ m ih =>
    have he := (pulseMap_inside (E:=E) K (intensity_range hc z)).mul ih
    rw [max_self] at he
    rw [profile,pow_succ']
    exact he

end HaefligerThurston.Placement
