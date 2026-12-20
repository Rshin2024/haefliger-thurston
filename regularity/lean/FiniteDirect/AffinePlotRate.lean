import FiniteDirect.AffinePlotContinuity
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Linear decay of all fixed spatial jet norms on fine meshes

The joint spatial derivatives of F(t) F(s)⁻¹ vary in Lipschitz fashion
on the two compact parameter simplexes and the common support ball.
Each displacement jet vanishes on the diagonal.
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot.Stairs
open Rapid Set Metric
open scoped ContDiff

variable {P E Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p : ℕ}

lemma spatial_rate {u : P → E → Y} {S : Set (P × E)}
    (hc : IsCompact S) (hs : Convex ℝ S)
    (h : ∀ z ∈ S, ContDiffAt ℝ ∞ (Function.uncurry u) z) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ∀ w ∈ S,
      ‖iteratedFDeriv ℝ k (u z.1) z.2‖ - ‖iteratedFDeriv ℝ k (u w.1) w.2‖ ≤ C * dist z w := by
  induction k generalizing Y with
  | zero =>
    have hu : ContDiffOn ℝ ∞ (Function.uncurry u) S :=
      fun z hz => (h z hz).contDiffWithinAt
    obtain ⟨C,hC⟩ := hu.exists_lipschitzOnWith (by simp) hs hc
    refine ⟨C,C.coe_nonneg,?_⟩
    intro z hz w hw
    rw [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_zero]
    have e := hC.dist_le_mul z hz w hw
    rw [dist_eq_norm] at e
    exact (norm_sub_norm_le _ _).trans e
  | succ k ih =>
    simp_rw [← norm_iteratedFDeriv_fderiv]
    exact ih (u:=fun p => fderiv ℝ (u p)) (fun z hz => spatial_smooth (h z hz))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] {S : Set P} {F : P → Diff E}

lemma ratio_rate (hc : IsCompact S) (hs : Convex ℝ S) (h : Regular S F) {r : ℝ}
    (hk : ∀ p ∈ S, Inside (F p).val r) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, ∀ s ∈ S, ∀ x,
      ‖iteratedFDeriv ℝ k (move (F t * (F s)⁻¹)) x‖ ≤ C * dist t s := by
  let u := fun p => move (ratio F p)
  have hu (v : (P × P) × E) (hv : v ∈ (S ×ˢ S) ×ˢ closedBall (0:E) r) :
      ContDiffAt ℝ ∞ (Function.uncurry u) v :=
    (h.ratio.at_point hv.1).sub contDiffAt_snd
  obtain ⟨C,hC,he⟩ := spatial_rate ((hc.prod hc).prod (isCompact_closedBall (0:E) r))
    ((hs.prod hs).prod (convex_closedBall _ _)) hu k
  refine ⟨C,hC,?_⟩
  intro t ht s hs x
  by_cases hx : x ∈ closedBall (0:E) r
  · have hd := he ((t,s),x) ⟨⟨ht,hs⟩,hx⟩ ((s,s),x) ⟨⟨hs,hs⟩,hx⟩
    have hz : ‖iteratedFDeriv ℝ k (u (s,s)) x‖ = 0 := by
      change ‖iteratedFDeriv ℝ k (move (F s * (F s)⁻¹)) x‖ = 0
      rw [mul_inv_cancel]
      exact le_antisymm (Size.one k x k le_rfl) (norm_nonneg _)
    simp only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,hz,sub_zero] at hd
    exact hd
  · have hi := ratio_inside (F:=F) (hk t ht) (hk s hs)
    exact ((Fixes.off (n:=k) isClosed_closedBall (Inside.fixes (u:=ratio F (t,s)) hi) hx)
      k le_rfl).trans (mul_nonneg hC dist_nonneg)

def Controlled (r : ℕ) (C : ℝ) (σ : Plot E p) :=
  ∀ t s, gauge (σ.val t * (σ.val s)⁻¹) r ≤ C * dist t.val s.val

theorem plot_rate (σ : Plot E p) (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ Controlled r C σ := by
  obtain ⟨F,hF,he⟩ := σ.smooth
  obtain ⟨b,hb⟩ := σ.support
  have hk (t : Param p) (ht : t ∈ domain p) : Inside (F t).val b := by
    rw [he ⟨t,ht⟩]
    exact hb _
  choose C hC hu using fun k : Fin (r+1) =>
    ratio_rate (compact p) (convex_stdSimplex _ _) hF hk k.val
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
  refine ⟨C j,hC j,?_⟩
  intro t s
  apply gauge_le
  intro x k hk
  let i : Fin (r+1) := ⟨k,by omega⟩
  have h := hu i t.val t.property s.val s.property x
  rw [he t,he s] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ _)) dist_nonneg)

end FiniteOrderTools.AffinePlot.Stairs
