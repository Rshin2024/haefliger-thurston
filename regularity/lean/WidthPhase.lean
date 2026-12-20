import WidthAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! A cutoff on concentric balls whose gap is proportional to β.
The phase is ((1 + tβ)^2 - ‖x‖^2) / ((t-s)β). -/
noncomputable section
namespace HaefligerThurston.Width
open Metric Filter Topology
open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def rad (s : ℝ) (p : Param) := 1 + s * p.val
def speed (s t : ℝ) (p : Param) := ((t-s) * p.val)⁻¹

def phase (ι : Type) [Fintype ι] [DecidableEq ι] (s t : ℝ) : Family ι :=
  scalar ι (speed s t) * (scalar ι (fun p => rad t p ^ 2) -
    ∑ i, (base ι).coord i * (base ι).coord i)

lemma eval_phase (s t : ℝ) (p : Param) (x : Smooth.Space ι) :
    ev p x (phase ι s t) = (rad t p ^ 2 - ‖x‖^2) / ((t-s)*p.val) := by
  have eq : (Smooth.value x) ((∑ i, (base ι).coord i * (base ι).coord i : Family ι) p) = ‖x‖^2 := by
    rw [Finset.sum_apply,map_sum,EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    change x i * x i = ‖x i‖ ^ 2
    rw [Real.norm_eq_abs,sq_abs,pow_two]
  rw [ev,phase,Pi.mul_apply,Pi.sub_apply,map_mul,map_sub,eq]
  change speed s t p * (rad t p ^ 2 - ‖x‖^2) = _
  rw [speed,div_eq_mul_inv,mul_comm]

lemma phase_d (s t : ℝ) (i : ι) :
    (base ι).d i (phase ι s t) =
      scalar ι (speed s t) * (- ((base ι).coord i + (base ι).coord i)) := by
  simp only [phase,Derivation.leibniz,scalar_d,map_sub,map_sum,Chart.onCoord,smul_eq_mul,
    mul_ite,mul_zero,mul_one,Finset.sum_add_distrib,add_zero,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,zero_sub]

lemma phase_growth {s t : ℝ} (ht : s < t) (i : ι) :
    Growth 1 ((base ι).d i (phase ι s t)) := by
  rw [phase_d]
  have d : Growth 1 (scalar ι (speed s t)) := by
    apply scalar_growth ι _ _ (t-s)⁻¹ (inv_nonneg.mpr (sub_nonneg.mpr ht.le))
    intro p
    have hp := p.property.1
    have h := sub_pos.mpr ht
    rw [speed,abs_of_pos (by positivity),pow_one]
    exact le_of_eq (by field_simp)
  exact d.mul (growth_fixed (- ((Smooth.chart ι).coord i + (Smooth.chart ι).coord i)))
end HaefligerThurston.Width
