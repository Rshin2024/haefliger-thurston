import Gap.ABands
import Gap.AFinite
import Gap.ALimit
import Gap.AMoment

/-! From integrated even moments of dyadic Haar differences to a bound
on all inputs supported in the working interval. -/
noncomputable section
namespace Gap
open scoped InnerProductSpace

/-- One terminal power suffices for all scales in a finite interval. -/
private theorem A_accumulate {P : Op} (hs : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ)
    {a b : ℕ} {k : ℕ → ℕ} (hk : ∀ i ∈ Finset.Ico a b, 0 < k i) {c : ℝ}
    (ht : (∑ i ∈ Finset.Ico a b, c^(2*k i) * ATrace P ((2:ℝ)^i) (2*k i)) ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ ∀ y,
      AHigh a b (((c • P)^(2*m+1)) y) (((c • P)^(2*m+1)) y) ≤
        ‖y + ((c • P)^(2*m)) y‖^2 := by
  let m := (∑ i ∈ Finset.Ico a b, k i) + 1
  refine ⟨m, Nat.succ_pos _, ?_⟩
  intro y
  have h := mul_le_mul_of_nonneg_right ht (sq_nonneg ‖y + ((c • P)^(2*m)) y‖)
  rw [Finset.sum_mul, one_mul] at h
  refine le_trans (Finset.sum_le_sum ?_) h
  intro i hi
  have hm : k i ≤ m :=
    (Finset.single_le_sum (f := k) (fun j _ => Nat.zero_le (k j)) hi).trans (Nat.le_succ _)
  exact A_moment hs (pow_pos zero_lt_two i) (hk i hi) hm y

/-- On the working interval the norm of the average is controlled by a
single coarse interval energy and a prescribed multiple of the input norm. -/
theorem A_bound {P : Op} (hs : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ)
    (hp : ∀ x, ‖P x‖ ≤ ‖x‖) {c : ℝ} (hc : 1 ≤ c) (htrace : ATraceBound P c) :
    AConclusion P c := by
  obtain ⟨a,ha⟩ := htrace
  refine ⟨a, ?_⟩
  intro x hx
  refine A_limit hc a x (tendsto_B x) ?_
  intro b hab
  obtain ⟨k,hk,ht⟩ := ha b hab
  obtain ⟨m,hm,hw⟩ := A_accumulate hs hk ht
  have hcn := zero_le_one.trans hc
  have hsym (u v : H) : ⟪(c • P) u,v⟫_ℝ = ⟪u,(c • P) v⟫_ℝ := by
    rw [smul_apply, smul_apply,
      real_inner_smul_left, real_inner_smul_right, hs]
  have hn (u : H) : ‖(c • P) u‖ ≤ c * ‖u‖ := by
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcn]
    exact mul_le_mul_of_nonneg_left (hp u) hcn
  have hr (u : H) : ARest b u u ≤ ‖u‖^2 := by
    rw [ARest, real_inner_self_eq_norm_sq]
    exact sub_le_self _ (B_nonneg (pow_pos zero_lt_two b) u)
  exact A_finite hsym hcn hn a b x (A_low_form a) (A_high_form a b) (A_rest_form b)
    (B_le (pow_pos zero_lt_two a)) (A_high_le hab x hx) hr
    (fun w => A_split hab x w hx) hm hw

#print axioms A_bound

end Gap
