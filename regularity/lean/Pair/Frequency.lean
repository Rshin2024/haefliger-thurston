import Pair.Base
import Mathlib.MeasureTheory.Measure.Restrict

/-! Compact frequency window and its normalized volume. -/
noncomputable section
namespace HTPair
open Metric MeasureTheory
open scoped ENNReal

def center (d : Shape) : E d := (3/2:ℝ) • basis 0
abbrev window (d : Shape) := closedBall (center d) (1/4)
abbrev Freq (d : Shape) := ↥(window d)

def mass (d : Shape) : ℝ≥0∞ := volume (window d)
def law (d : Shape) : Measure (Freq d) :=
  (mass d)⁻¹ • Measure.comap (Subtype.val : Freq d → E d) volume

def unit (d : Shape) (q : Freq d) : E d := (‖q.val‖)⁻¹ • q.val

instance (d : Shape) : CompactSpace (Freq d) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

instance (d : Shape) : Nonempty (Freq d) := ⟨⟨center d,mem_closedBall_self (by norm_num)⟩⟩

lemma norm_freq {d : Shape} (q : Freq d) : 1 ≤ ‖q.val‖ ∧ ‖q.val‖ ≤ 2 := by
  have hc : ‖center d‖ = 3/2 := by
    simp [center,norm_smul,basis]
  have h := mem_closedBall.mp q.property
  rw [dist_eq_norm] at h
  have u := norm_sub_norm_le (center d) q.val
  rw [norm_sub_rev] at u
  constructor <;> linarith [norm_sub_norm_le q.val (center d)]

lemma mass_pos (d : Shape) : 0 < mass d := by
  have h : 0 < volume (ball (center d) (1/4)) :=
    isOpen_ball.measure_pos volume ⟨_,mem_ball_self (by norm_num)⟩
  exact h.trans_le (measure_mono ball_subset_closedBall)

lemma mass_lt_top (d : Shape) : mass d < ∞ :=
  (isCompact_closedBall _ _).measure_lt_top

lemma law_map (d : Shape) :
    (law d).map Subtype.val = (mass d)⁻¹ • (volume.restrict (window d)) := by
  rw [law,Measure.map_smul, map_comap_subtype_coe measurableSet_closedBall]

instance (d : Shape) : IsProbabilityMeasure (law d) where
  measure_univ := by
    rw [law,Measure.smul_apply, smul_eq_mul, comap_subtype_coe_apply
        measurableSet_closedBall,Set.image_univ, Subtype.range_coe]
    exact ENNReal.inv_mul_cancel (mass_pos d).ne' (mass_lt_top d).ne

end HTPair
