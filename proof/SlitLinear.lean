import SlitRealize
import ThinArrayBand

/-!
# Additional linear strips, without a lower bound on nonzero angles

An arbitrary family of bounded linear maps to a fixed finite-dimensional
space is allowed. In particular its kernel dimension may vary freely
from slot to slot. A second variant imposes a fixed open reserved band.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Set Filter Metric Real
open scoped ContDiff

variable {I P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {a : Weight I} {R : ℝ}

structure Test (I P Q : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  L : I → P →L[ℝ] Q
  bound : ℝ
  positive : 0 < bound
  norm : ∀ i, ‖L i‖ ≤ bound

namespace Test

variable (B : Test I P Q)

lemma value (i : I) (y : P) : ‖B.L i y‖ ≤ B.bound * ‖y‖ :=
  ((B.L i).le_opNorm y).trans (mul_le_mul_of_nonneg_right (B.norm i) (norm_nonneg _))

lemma shift (i : I) (x y : P) : ‖B.L i y‖ ≤ B.bound * dist y x + ‖B.L i x‖ := by
  have h := B.value i (y-x)
  rw [map_sub,← dist_eq_norm y x] at h
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h le_rfl)

def strips : Profile I P where
  allows i t R := (B.L i) ⁻¹' (closedBall 0 (exp (-t)*R))
  grow := fun {_ _ _ _ _} e hr hs => preimage_mono (closedBall_subset_closedBall
    (mul_le_mul (exp_le_exp.mpr (neg_le_neg e)) hs hr (exp_pos _).le))
  radial := by
    intro i t R u hu hv y hy
    rw [mem_preimage,mem_closedBall_zero_iff,map_smul,norm_smul,Real.norm_of_nonneg hu]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans (mem_closedBall_zero_iff.mp hy)
  central a w R hr := by
    refine ⟨B.bound*R,mul_nonneg B.positive.le hr,Eventually.of_forall (fun i x hx => ?_)⟩
    rw [mem_preimage,mem_closedBall_zero_iff,mul_left_comm]
    exact (B.value i x).trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp hx) B.positive.le)

lemma strip_iff (i : I) (t R : ℝ) (x : P) :
    x ∈ B.strips.allows i t R ↔ ‖B.L i x‖ ≤ exp (-t)*R := mem_closedBall_zero_iff

def band : Profile I P where
  allows i _ R := (B.L i) ⁻¹' (closedBall 0 (margin R))
  grow := fun {_ _ _ _ _} _ _ hs => preimage_mono (closedBall_subset_closedBall
    (margin_mono.monotone hs))
  radial := by
    intro i t R u hu hv y hy
    rw [mem_preimage,mem_closedBall_zero_iff,map_smul,norm_smul,Real.norm_of_nonneg hu]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans (mem_closedBall_zero_iff.mp hy)
  central a w R hr := by
    have hB := B.positive
    have hm := margin_pos zero_lt_one
    refine ⟨1,zero_le_one,?_⟩
    filter_upwards [witness_small w (div_pos hm (show 0 < B.bound*(R+1) by positivity))] with i hi
    intro x hx
    rw [mem_preimage,mem_closedBall_zero_iff]
    apply (B.value i x).trans
    apply (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hB.le).trans
    have e := (le_div_iff₀ (show 0 < B.bound*(R+1) by positivity)).mp hi
    nlinarith [mul_pos hB (exp_pos (-w.val i))]

lemma band_iff (i : I) (t R : ℝ) (x : P) :
    x ∈ B.band.allows i t R ↔ ‖B.L i x‖ ≤ margin R := mem_closedBall_zero_iff

variable [FiniteDimensional ℝ Q]

theorem strips_admissible : B.strips.Admissible where
  slack a w R hr := by
    refine ⟨B.bound+R,add_nonneg B.positive.le hr,Eventually.of_forall (fun i x hx y hy => ?_)⟩
    rw [B.strip_iff] at hx ⊢
    apply (B.shift i x y).trans
    rw [mul_add,mul_comm _ B.bound]
    exact add_le_add (mul_le_mul_of_nonneg_left hy B.positive.le) hx
  cutoff a w R hr := by
    let χ : ContDiffBump (0:Q) := ⟨R+1,R+2,by linarith,by linarith⟩
    let J := fun i => exp (w.val i) • B.L i
    have hj : Moderate w.val (fun i => ‖J i‖) := by
      refine ⟨fun _ => norm_nonneg _,B.bound,1,B.positive.le,zero_le_one,?_⟩
      intro i
      change ‖exp (w.val i) • B.L i‖ ≤ B.bound * exp (1*w.val i)
      rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le,one_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (B.norm i) (exp_pos _).le
    have e (i) (x : P) (S : ℝ) : x ∈ B.strips.allows i (w.val i) S ↔ ‖J i x‖ ≤ S := by
      rw [B.strip_iff,exp_neg,← div_eq_inv_mul,le_div_iff₀' (exp_pos _)]
      change _ ↔ ‖exp (w.val i) • B.L i x‖ ≤ S
      rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    refine ⟨R+2,_,by positivity,CostField.linear χ.contDiff χ.hasCompactSupport J hj,
      Eventually.of_forall (fun i => ⟨?_,?_⟩)⟩
    · intro x hx
      exact χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr
        (((e i x R).mp hx).trans (le_add_of_nonneg_right zero_le_one)))
    intro x hx
    exact χ.zero_of_le_dist (by rw [dist_zero_right];exact (not_le.mp (mt (e i x _).mpr hx)).le)

theorem band_admissible : B.band.Admissible where
  slack a w R hr := by
    have hm : 0 < margin (R+1) - margin R := sub_pos.mpr (margin_mono (by linarith))
    refine ⟨R+1,by positivity,?_⟩
    filter_upwards [witness_small w (div_pos hm B.positive)] with i hi
    intro x hx y hy
    rw [B.band_iff] at hx ⊢
    have e := (le_div_iff₀' B.positive).mp (hy.trans hi)
    exact (B.shift i x y).trans (by linarith)
  cutoff a w R hr := by
    let χ : ContDiffBump (0:Q) := ⟨margin (R+1),margin (R+2),
      margin_pos (by positivity),margin_mono (by linarith)⟩
    have hL := ThinArray.Internal.moderate_smaller (Moderate.const w.val B.positive.le)
      (fun i => norm_nonneg (B.L i)) B.norm
    refine ⟨R+2,_,by positivity,CostField.linear χ.contDiff χ.hasCompactSupport B.L hL,
      Eventually.of_forall (fun i => ⟨?_,?_⟩)⟩
    · intro x hx
      exact χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr
        (((B.band_iff i (w.val i) R x).mp hx).trans (margin_mono.monotone
          (le_add_of_nonneg_right zero_le_one))))
    intro x hx
    exact χ.zero_of_le_dist (by rw [dist_zero_right];exact
      (not_le.mp (mt (B.band_iff i _ _ x).mpr hx)).le)

end Test

theorem Profile.core_realized (I P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] : (Profile.core I P).Realized := by
  let B : Test I P P := ⟨fun _ => ContinuousLinearMap.id ℝ P,1,zero_lt_one,
    fun _ => ContinuousLinearMap.norm_id_le⟩
  exact B.strips_admissible.realized

end HaefligerThurston.ThinArray.Slit
