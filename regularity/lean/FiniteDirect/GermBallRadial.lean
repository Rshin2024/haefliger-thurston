import FiniteDirect.Order
import FiniteDirect.GermFiber
import FiniteCritical.HurSphereGlue
import FiniteDirect.OpenSphereCoordinates

/-!
# Radial rescaling for the simplex

The mass of the minimum-corrected coordinates is positive away from the
origin and homogeneous under nonnegative dilations. Replace the Euclidean
length of a vector by this mass and keep its direction. At zero the norm
formula gives continuity without dividing by a nonzero lower bound.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Radial
open Hur Points.Coordinates
open scoped Topology

variable {k : ℕ}

def radius (z : Model (k+1)) : ℝ := mass (Nat.lt_succ_self k) z

omit [FiniteDirect.Regularity] in
lemma radius_cont (k : ℕ) : Continuous (radius (k:=k)) :=
  mass_cont (Nat.lt_succ_self k)

omit [FiniteDirect.Regularity] in
lemma radius_nonneg (z : Model (k+1)) : 0 ≤ radius z := by
  unfold radius mass
  exact Finset.sum_nonneg (fun j _ => lifted_nonneg (Nat.lt_succ_self k) z j)

omit [FiniteDirect.Regularity] in
lemma radius_pos {z : Model (k+1)} (hz : z ≠ 0) : 0 < radius z := by
  apply (region_iff (Nat.lt_succ_self k) z).mpr
  by_contra! h
  apply hz
  ext j
  exact h j

omit [FiniteDirect.Regularity] in
lemma raw_smul (z : Model (k+1)) (c : ℝ) (j : Fin (k+2)) :
    raw (Nat.lt_succ_self k) (c • z) j = c * raw (Nat.lt_succ_self k) z j := by
  cases j using Fin.lastCases with
  | last => rw [end_zero,end_zero,mul_zero]
  | cast j => rw [first,first]; rfl

omit [FiniteDirect.Regularity] in
lemma minimum_smul (z : Model (k+1)) {c : ℝ} (hc : 0 ≤ c) :
    minimum (Nat.lt_succ_self k) (c • z) = c * minimum (Nat.lt_succ_self k) z := by
  apply le_antisymm
  · obtain ⟨i,hi⟩ := vanishes (Nat.lt_succ_self k) z
    refine (Finset.inf'_le _ (Finset.mem_univ i)).trans_eq ?_
    rw [raw_smul,sub_eq_zero.mp hi]
  · apply Finset.le_inf'
    intro i hi
    rw [raw_smul]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hi) hc

omit [FiniteDirect.Regularity] in
lemma radius_smul (z : Model (k+1)) {c : ℝ} (hc : 0 ≤ c) :
    radius (c • z) = c * radius z := by
  unfold radius mass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold lifted
  rw [raw_smul,minimum_smul _ hc,mul_sub]

omit [FiniteDirect.Regularity] in
lemma radius_zero (k : ℕ) : radius (0 : Model (k+1)) = 0 := by
  simpa using radius_smul (0 : Model (k+1)) (le_refl (0 : ℝ))

def outward (z : Model (k+1)) : Model (k+1) := (radius z / ‖z‖) • z

def inward (z : Model (k+1)) : Model (k+1) := (‖z‖ / radius z) • z

omit [FiniteDirect.Regularity] in
lemma norm_outward (z : Model (k+1)) : ‖outward z‖ = radius z := by
  by_cases h : z = 0
  · simp [h,outward,radius_zero]
  rw [outward,norm_smul,Real.norm_of_nonneg (div_nonneg (radius_nonneg z) (norm_nonneg z)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

omit [FiniteDirect.Regularity] in
lemma radius_inward (z : Model (k+1)) : radius (inward z) = ‖z‖ := by
  by_cases h : z = 0
  · simp [h,inward,radius_zero]
  rw [inward,radius_smul _ (div_nonneg (norm_nonneg z) (radius_nonneg z)),
    div_mul_cancel₀ _ (radius_pos h).ne']

omit [FiniteDirect.Regularity] in
lemma inward_outward (z : Model (k+1)) : inward (outward z) = z := by
  by_cases h : z = 0
  · simp [h,outward,inward]
  have c := div_pos (radius_pos h) (norm_pos_iff.mpr h)
  rw [inward,norm_outward,outward,radius_smul _ c.le,smul_smul,div_mul_eq_mul_div,
    mul_comm (radius z),div_self (mul_pos c (radius_pos h)).ne',one_smul]

omit [FiniteDirect.Regularity] in
lemma outward_inward (z : Model (k+1)) : outward (inward z) = z := by
  by_cases h : z = 0
  · simp [h,outward,inward]
  have c := div_pos (norm_pos_iff.mpr h) (radius_pos h)
  rw [outward,radius_inward,inward,norm_smul,Real.norm_of_nonneg c.le,smul_smul,
    div_mul_eq_mul_div,mul_comm ‖z‖,div_self (mul_pos c (norm_pos_iff.mpr h)).ne',one_smul]

omit [FiniteDirect.Regularity] in
lemma outward_cont (k : ℕ) : Continuous (outward (k:=k)) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases h : z = 0
  · subst z
    change Filter.Tendsto outward (𝓝 (0 : Model (k+1))) (𝓝 (outward 0))
    rw [show outward (0 : Model (k+1)) = 0 by simp [outward],
      tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_outward]
    exact (radius_zero k) ▸ (radius_cont k).tendsto 0
  exact ((radius_cont k).continuousAt.div continuousAt_id.norm
    (norm_ne_zero_iff.mpr h)).smul continuousAt_id

end FiniteOrderTools.FiniteGerms.Radial
