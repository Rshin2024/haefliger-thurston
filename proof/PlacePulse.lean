import PlaceStrip
import ShiftCompression

/-!
# Smooth compactly supported address motions with passive variables

Conjugating the cutoff rational shift by x ↦ (1−x)/2 gives an
extension across the accumulation point 1. It is allowed to act on
a small region beyond the accumulation point. All passive variables
are fixed, and one compact cutoff controls the whole working ball.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid Shifts Real Set Metric
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def frame (E : Type) : Equiv.Perm (ℝ × E) where
  toFun z := ((1-z.1)/2,z.2)
  invFun z := (1-2*z.1,z.2)
  left_inv z := Prod.ext (by dsimp; ring) rfl
  right_inv z := Prod.ext (by dsimp; ring) rfl

lemma frame_smooth (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContDiff ℝ ∞ (frame E) :=
  ((contDiff_const.sub contDiff_fst).div_const _).prodMk contDiff_snd

lemma frame_back (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContDiff ℝ ∞ (frame E).symm :=
  (contDiff_const.sub (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd

variable [FiniteDimensional ℝ E]

def passive (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ℝ) : ContDiffBump (0:E) := ⟨|K|+1,|K|+2,by positivity,by linarith⟩

def signal (K c : ℝ) (y : E) := c * passive E K y

variable {c : ℝ}

lemma signal_range (K : ℝ) (hc : c ∈ Icc (0:ℝ) 1) (y : E) :
    signal K c y ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hc.1 (passive E K).nonneg,
    mul_le_one₀ hc.2 (passive E K).nonneg (passive E K).le_one⟩

lemma signal_smooth (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K c : ℝ) : ContDiff ℝ ∞ (signal (E:=E) K c) :=
  contDiff_const.mul (passive E K).contDiff

def pulseMap (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ℝ) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) : Equiv.Perm (ℝ × E) :=
  (frame E).trans ((skewEquiv (signal K c) (signal_range K hc)).trans (frame E).symm)

lemma pulseMap_eval (K : ℝ) (hc : c ∈ Icc (0:ℝ) 1) (z : ℝ × E) :
    pulseMap E K hc z = (1 - 2 * ψ (signal K c z.2) ((1-z.1)/2),z.2) := rfl

lemma pulseMap_inside (K : ℝ) (hc : c ∈ Icc (0:ℝ) 1) :
    Inside (pulseMap E K hc) (|K|+5) := by
  intro z hz
  rw [pulseMap_eval]
  refine Prod.ext ?_ rfl
  change 1-2*ψ _ _ = _
  rw [Prod.norm_def,Real.norm_eq_abs] at hz
  rcases lt_max_iff.mp hz with h|h
  · have he : 2 ≤ |(1-z.1)/2| := by
      have h₁ : 5 < |z.1| := by linarith [abs_nonneg K]
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      rcases lt_abs.mp h₁ with u|u <;> linarith [le_abs_self (1-z.1),neg_le_abs (1-z.1)]
    rw [ψ_out _ he]
    ring
  · have he : passive E K z.2 = 0 := (passive E K).zero_of_le_dist (by
      rw [dist_zero_right]
      exact (by linarith : |K|+2 ≤ ‖z.2‖))
    rw [signal,he,mul_zero,ψ_zero]
    ring

def pulse (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ℝ) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) : Diff (ℝ × E) :=
  ⟨pulseMap E K hc,
    (frame_back E).comp ((skew_smooth (signal_smooth E K c) (signal_range K hc)).comp
      (frame_smooth E)),
    (frame_back E).comp ((skew_inverse_smooth (signal_smooth E K c) (signal_range K hc)).comp
      (frame_smooth E)),
    |K|+5,pulseMap_inside K hc⟩

lemma pulse_zero (K : ℝ) (hc : (0:ℝ) ∈ Icc (0:ℝ) 1) : pulse E K hc = 1 := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=ℝ × E)
  intro z
  change pulseMap E K hc z = z
  rw [pulseMap_eval,signal,zero_mul,ψ_zero]
  exact Prod.ext (by dsimp;ring) rfl

lemma pulse_active (K : ℝ) (hc : c ∈ Icc (0:ℝ) 1) {z : ℝ × E}
    (hx : |z.1| < 1) (hy : ‖z.2‖ ≤ |K|+1) :
    pulse E K hc • z = (travel (ε*c/2) z.1,z.2) := by
  have he : passive E K z.2 = 1 := (passive E K).one_of_mem_closedBall
    (mem_closedBall_zero_iff.mpr hy)
  have hf : |(1-z.1)/2| ≤ 1 := abs_le.mpr (by constructor <;> linarith [(abs_lt.mp hx).1,
    (abs_lt.mp hx).2])
  change pulseMap E K hc z = _
  rw [pulseMap_eval,signal,he,mul_one,ψ,f_one hf,mul_one,travel,rat]
  refine Prod.ext ?_ rfl
  dsimp only
  rw [show ε*c*((1-z.1)/2) = ε*c/2*(1-z.1) by ring,←mul_div_assoc]
  ring

end HaefligerThurston.Placement
