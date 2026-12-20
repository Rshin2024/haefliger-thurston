import FirstOrder.Base

/-! A global smooth map into the closed simplex whose restriction commutes
with face inclusions. The correction is zero on the affine hyperplane. -/

noncomputable section
namespace HTFirst.A
open FiniteTransport

variable {k : ℕ}

private def weight (s : Parameters k) (i : Fin (k+1)) : ℝ :=
  s i ^ 2 + (1 - ∑ j, s j) ^ 2

private lemma weight_nonneg (s : Parameters k) (i : Fin (k+1)) : 0 ≤ weight s i :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma total_pos (s : Parameters k) : 0 < ∑ i, weight s i := by
  apply Finset.sum_pos' (fun i _ => weight_nonneg s i)
  by_cases h : ∀ i, s i = 0
  · exact ⟨0, Finset.mem_univ _, by simp [weight, h]⟩
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact ⟨i, Finset.mem_univ _, add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi) (sq_nonneg _)⟩

def R (k : ℕ) (s : Parameters k) : Δ k := by
  refine ⟨fun i => weight s i / ∑ j, weight s j,
    fun i => div_nonneg (weight_nonneg s i) (total_pos s).le, ?_⟩
  rw [← Finset.sum_div, div_self (total_pos s).ne']

theorem R_smooth (k : ℕ) : ContDiff ℝ 1 (fun s => (R k s).val) := by
  have hc (i : Fin (k+1)) : ContDiff ℝ 1 (fun s : Parameters k => s i) :=
    (ContinuousLinearMap.proj i : Parameters k →L[ℝ] ℝ).contDiff
  have hw (i : Fin (k+1)) : ContDiff ℝ 1 (fun s : Parameters k => weight s i) :=
    ((hc i).pow 2).add ((contDiff_const.sub (ContDiff.sum fun j _ => hc j)).pow 2)
  apply contDiff_pi.mpr
  intro i
  exact (hw i).div (ContDiff.sum fun j _ => hw j) fun s => (total_pos s).ne'

def rho (a : Δ k) : Δ k := R k a.val

theorem rho_apply (a : Δ k) (i : Fin (k+1)) :
    (rho a).val i = a.val i ^ 2 / ∑ j, a.val j ^ 2 := by
  simp [rho, R, weight, a.property.2]

theorem rho_face (j : Fin (k+2)) (a : Δ k) :
    rho (stdSimplex.map j.succAbove a) = stdSimplex.map j.succAbove (rho a) := by
  have hz (t : Δ k) : (stdSimplex.map j.succAbove t).val j = 0 := by
    change FunOnFinite.linearMap ℝ ℝ j.succAbove t.val j = 0
    simp [FunOnFinite.linearMap_apply_apply]
  have hi (t : Δ k) (i : Fin (k+1)) :
      (stdSimplex.map j.succAbove t).val (j.succAbove i) = t.val i := by
    change FunOnFinite.linearMap ℝ ℝ j.succAbove t.val (j.succAbove i) = _
    simp [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  have hs : (∑ i, (stdSimplex.map j.succAbove a).val i ^ 2) = ∑ i, a.val i ^ 2 := by
    rw [Fin.sum_univ_succAbove _ j]
    simp [hz, hi]
  apply Subtype.ext
  funext i
  rw [rho_apply, hs]
  cases i using Fin.succAboveCases j
  · simp [hz]
  · rw [hi, hi, rho_apply]

end HTFirst.A
