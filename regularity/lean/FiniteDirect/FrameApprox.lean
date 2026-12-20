import FiniteDirect.Order
import FiniteDirect.FrameAmbient
import FiniteDirect.FrameTolerance

/-! Cʳ approximation of all coefficients, preserving their prescribed zeros. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
namespace Front

variable {d : FramedCover n m X} {b : Buffer d} {x : X}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem ambient_parameters [CompactSpace X] (b : Buffer d)
    (r : X → V) (cr : Continuous r) (ir : Function.Injective r) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : V → Param n m, ContDiff ℝ FiniteDirect.order g ∧ (∀ x, b.Permitted x (g (r x))) ∧
      ∀ x, ‖g (r x) - central d x‖ < ε := by
  let U (y : X) : Set X := {x | ‖central d y - central d x‖ < ε/2 ∧
      ∀ a, (central d y).1 a ≠ 0 → x ∈ interior (b.L a)}
  have op (y : X) : IsOpen (U y) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨h₁,h₂⟩
    have hu : Continuous (fun z => ‖central d y - central d z‖) :=
      (continuous_const.sub (central_cont d)).norm
    exact Filter.inter_mem (hu.continuousAt.eventually (gt_mem_nhds h₁))
      (eventually_all.mpr fun a => by
        by_cases ha : (central d y).1 a = 0
        · exact Eventually.of_forall fun _ h => (h ha).elim
        filter_upwards [isOpen_interior.mem_nhds (h₂ a ha)] with _ h
        exact fun _ => h)
  have live (y : X) : y ∈ U y := by
    refine ⟨by rw [sub_self,norm_zero]; exact half_pos hε,fun i hi => ?_⟩
    exact b.room i (subset_closure (show (d.w y).val i ≠ 0 from
      fun e => hi (coeff_zero d _ _ e)))
  obtain ⟨s,w,hs,hn,ht,hz⟩ := ambient_average r cr ir U op live
  let g (z : V) := ∑ t ∈ s, w t z • central d t
  refine ⟨g,(ContDiff.sum (fun t _ => (hs t).smul
    (g:=fun _ : V => central d t) contDiff_const)).of_le (by simp),?_,?_⟩
  · intro x i hi
    rw [show g (r x) = ∑ t ∈ s, w t (r x) • central d t from rfl,Prod.fst_sum,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro t _
    rw [Prod.smul_fst,Pi.smul_apply]
    by_cases he : (central d t).1 i = 0
    · rw [he]
      exact smul_zero (A:=Op n) (w t (r x))
    rw [hz t x (fun k => hi (interior_subset (k.2 i he)))]
    exact zero_smul ℝ ((central d t).1 i)
  · intro x
    have he : g (r x) - central d x = ∑ t ∈ s, w t (r x) • (central d t - central d x) := by
      have hq : (∑ t ∈ s, w t (r x) • central d x) = central d x := by
        rw [←Finset.sum_smul,ht,one_smul]
      simp only [smul_sub,Finset.sum_sub_distrib,hq]
      rfl
    rw [he]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    calc
      _ ≤ ∑ t ∈ s, ‖w t (r x) • (central d t - central d x)‖ := norm_sum_le _ _
      _ ≤ ∑ t ∈ s, w t (r x) * (ε/2) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [norm_smul,Real.norm_of_nonneg (hn _ _)]
        by_cases he : x ∈ U t
        · exact mul_le_mul_of_nonneg_left he.1.le (hn _ _)
        rw [hz t x he,zero_mul,zero_mul]
      _ = ε/2 := by rw [←Finset.sum_mul,ht,one_mul]

end Front
end FiniteOrderTools.FiniteGerms
