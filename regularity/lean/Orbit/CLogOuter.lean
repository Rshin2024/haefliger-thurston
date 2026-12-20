import Orbit.CDet
import Orbit.CEntry

/-! A common bound for the jets of the logarithm of the absolute
determinant on a norm ball with a positive determinant lower bound. -/

noncomputable section
namespace HTOrbit

open Metric Set

def logDet {d : Shape} (A : Matrix d) : ℝ := Real.log |A.det|

theorem logDet_regular {d : Shape} {A : Matrix d} (hA : 0 < A.det) :
    ContDiffAt ℝ d.d logDet A := by
  classical
  have hdet : ContDiff ℝ d.d (fun L : Matrix d => L.det) := by
    let b := Module.finBasis ℝ (E d)
    change ContDiff ℝ d.d (fun L : Matrix d => LinearMap.det L.toLinearMap)
    simp_rw [← LinearMap.det_toMatrix b, _root_.Matrix.det_apply']
    apply ContDiff.sum
    intro σ _
    apply ContDiff.mul contDiff_const
    apply contDiff_prod
    intro i _
    let a : Matrix d →ₗ[ℝ] ℝ := {
      toFun := fun L => LinearMap.toMatrix b b L.toLinearMap (σ i) i
      map_add' := by intros; simp
      map_smul' := by intros; simp }
    exact a.toContinuousLinearMap.contDiff
  unfold logDet
  simp only [Real.log_abs]
  exact hdet.contDiffAt.log hA.ne'

theorem logDet_bound (d : Shape) (a C : ℝ) (ha : 0 < a) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (A : Matrix d), ‖A‖ ≤ C → a ≤ A.det →
      ∀ i : ℕ, i ≤ d.d → ‖iteratedFDeriv ℝ i logDet A‖ ≤ M := by
  let K := closedBall (0 : Matrix d) C ∩ {A : Matrix d | a ≤ A.det}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const ContinuousLinearMap.continuous_det)
  have hb (i : Fin (d.d+1)) : ∃ M : ℝ, ∀ A ∈ K, ‖iteratedFDeriv ℝ i.val logDet A‖ ≤ M := by
    apply hK.exists_bound_of_continuousOn
    intro A hA
    have hi : i.val ≤ d.d := Nat.le_of_lt_succ i.isLt
    exact ((logDet_regular (ha.trans_le hA.2)).continuousAt_iteratedFDeriv
      (by exact_mod_cast hi)).continuousWithinAt
  choose M hM using hb
  obtain ⟨B,hB⟩ := (Set.finite_range M).bddAbove
  refine ⟨max B 1, le_max_right _ _, ?_⟩
  intro A hA hdet i hi
  let j : Fin (d.d+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  have hAK : A ∈ K := ⟨by simpa using hA, hdet⟩
  exact (hM j A hAK).trans ((hB (mem_range_self j)).trans (le_max_left _ _))

end HTOrbit
