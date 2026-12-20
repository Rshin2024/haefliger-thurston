import FactorAffine

/-!
# Fixed cutoffs and cumulative displacements

All cumulative cutoffs are supported in the ball of radius two. Their
uniform derivative bound fixes a single C¹ threshold for all partial maps.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry
open Set Metric
open scoped ContDiff NNReal

structure Atlas (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] where
  m : ℕ
  p : Fin m → X
  ρ : Fin m → X → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (ρ i)
  nonneg : ∀ i x, 0 ≤ ρ i x
  total : ∀ x, ∑ i, ρ i x ≤ 1
  cover : ∀ x, ‖x‖ ≤ 5/4 → ∑ i, ρ i x = 1
  supp : ∀ i, tsupport (ρ i) ⊆ patch (p i)

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem has_atlas (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] : Nonempty (Atlas X) := by
  obtain ⟨m,p,ρ,hs,hn,ht,hc,hp⟩ := finite_partition X
  exact ⟨⟨m,p,ρ,hs,hn,ht,hc,hp⟩⟩

namespace Atlas
variable (a : Atlas X)

def ψ (j : ℕ) (x : X) := ∑ i : Fin a.m with i.val < j, a.ρ i x

lemma ψ_zero (x : X) : a.ψ 0 x = 0 := by simp [ψ]

lemma ψ_end (x : X) (hx : ‖x‖ ≤ 5/4) : a.ψ a.m x = 1 := by
  simpa [ψ] using a.cover x hx

lemma ψ_step (i : Fin a.m) (x : X) : a.ψ (i.val+1) x = a.ψ i.val x + a.ρ i x := by
  unfold ψ
  have he : (Finset.univ.filter fun j : Fin a.m => j.val < i.val+1) =
      insert i (Finset.univ.filter fun j : Fin a.m => j.val < i.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ,true_and,Finset.mem_insert, Fin.ext_iff]
    omega
  rw [he,Finset.sum_insert (by simp),add_comm]

lemma ψ_bounds (j : ℕ) (x : X) : |a.ψ j x| ≤ 1 := by
  unfold ψ
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => a.nonneg i x)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    (fun i _ _ => a.nonneg i x)).trans (a.total x)

lemma ψ_contDiff (j : ℕ) : ContDiff ℝ ∞ (a.ψ j) :=
  ContDiff.sum (fun i _ => a.smooth i)

lemma ψ_compact [FiniteDimensional ℝ X] (j : ℕ) : HasCompactSupport (a.ψ j) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:X) 2)
  intro x hx
  rw [mem_closedBall,dist_zero_right] at hx
  apply Finset.sum_eq_zero
  intro i _
  by_contra hn
  have hp := a.supp i (subset_tsupport _ (show x ∈ Function.support (a.ρ i) from hn))
  rcases hp with ⟨_,h⟩ | ⟨_,_,h⟩ <;> linarith

lemma ψ_uniform [FiniteDimensional ℝ X] :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ j ≤ a.m, ∀ x, ‖fderiv ℝ (a.ψ j) x‖ ≤ L := by
  have h (j : Fin (a.m+1)) : ∃ M : ℝ, ∀ x, ‖fderiv ℝ (a.ψ j.val) x‖ ≤ M :=
    ((a.ψ_compact j.val).fderiv ℝ).exists_bound_of_continuous
      ((a.ψ_contDiff j.val).continuous_fderiv (by simp))
  choose M hM using h
  have h0 (i) : 0 ≤ M i := (norm_nonneg _).trans (hM i 0)
  refine ⟨∑ i, M i,Finset.sum_nonneg (fun i _ => h0 i),?_⟩
  intro j hj x
  let i : Fin (a.m+1) := ⟨j,by omega⟩
  exact (hM i x).trans (Finset.single_le_sum (f := M) (fun i _ => h0 i) (Finset.mem_univ i))

end Atlas

lemma cutoff_derivative {ψ : X → ℝ} {g : X → X} {L η : ℝ}
    (hl : 0 ≤ L) (he : 0 ≤ η)
    (hc : ContDiff ℝ ∞ ψ) (hg : ContDiff ℝ ∞ g) (x : X) (hψ : |ψ x| ≤ 1)
    (hd : ‖fderiv ℝ ψ x‖ ≤ L) (h0 : ‖g x‖ ≤ η) (h1 : ‖fderiv ℝ g x‖ ≤ η) :
    ‖fderiv ℝ (ψ • g) x‖ ≤ (1+L)*η := by
  rw [fderiv_smul (hc.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs]
  have hfirst := mul_le_mul hψ ((fderiv ℝ g x).le_of_opNorm_le h1 v)
    (norm_nonneg _) zero_le_one
  have hlast := mul_le_mul ((fderiv ℝ ψ x).le_of_opNorm_le hd v) h0
    (norm_nonneg _) (by positivity)
  linarith only [hfirst, hlast]

namespace Atlas
variable (a : Atlas X)

theorem cumulative [FiniteDimensional ℝ X] [Nontrivial X] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (η : ℝ), 0 ≤ η → C*η < 1 →
      ∀ g : X → X, ContDiff ℝ ∞ g → (∀ x, ‖g x‖ ≤ η) →
        (∀ x, ‖fderiv ℝ g x‖ ≤ η) →
        ∃ Q : Fin (a.m+1) → X ≃ₜ X, ∀ j, ContDiff ℝ ∞ (⇑(Q j)) ∧
          ContDiff ℝ ∞ (⇑(Q j).symm) ∧ (∀ x, Q j x = x + a.ψ j.val x • g x) ∧
          ∀ x, ‖fderiv ℝ (a.ψ j.val • g) x‖ ≤ C*η := by
  obtain ⟨L,hL,hD⟩ := a.ψ_uniform
  refine ⟨1+L,le_add_of_nonneg_right hL,?_⟩
  intro η he hl g hg h0 h1
  let K : ℝ≥0 := ⟨(1+L)*η,by positivity⟩
  have hk : K < 1 := (NNReal.coe_lt_coe).mp hl
  have hb (j : Fin (a.m+1)) (x : X) : ‖fderiv ℝ (a.ψ j.val • g) x‖ ≤ (1+L)*η :=
    cutoff_derivative hL he (a.ψ_contDiff _) hg x (a.ψ_bounds _ _) (hD _ (by omega) x) (h0 x) (h1 x)
  have hm (j : Fin (a.m+1)) := perturbation (u := a.ψ j.val • g)
    ((a.ψ_contDiff j.val).smul hg) hk (fun x => (NNReal.coe_le_coe).mp (hb j x))
  choose Q hQ hs hi using hm
  exact ⟨Q, fun j => ⟨hs j,hi j,hQ j,hb j⟩⟩

end Atlas
end HaefligerThurston.Factor.Geometry
