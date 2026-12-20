import Gap.LBridge

/-!
# Quantifier order for the scalar construction

A tighter matrix neighborhood can be used for any larger requested
neighborhood. The operator norm budget is chosen before selecting
an alphabet and the dyadic resolution.
-/
noncomputable section
namespace Gap
namespace Local

theorem tolerance {δ e : ℝ} (hd : 0 < δ) (he : 0 < e) :
    ∃ s c : ℝ, 0 < s ∧ s ≤ δ ∧ s ≤ 1/10 ∧ 1 ≤ c ∧ 6/c ≤ e := by
  let c := max 1 (6/e)
  have hc : 1 ≤ c := le_max_left _ _
  have hc' : 0 < c := zero_lt_one.trans_le hc
  refine ⟨min δ (1/10), c, lt_min hd (by norm_num), min_le_left _ _,
    min_le_right _ _, hc, ?_⟩
  rw [div_le_iff₀ hc',mul_comm]
  exact (div_le_iff₀ he).mp (le_max_right _ _)

def Acts.relax {δ δ' : ℝ} {T : Op} (A : Acts δ T) (h : δ ≤ δ') : Acts δ' T where
  I := A.I
  A := A.A
  det := A.det
  near i := ⟨(A.near i).1.trans h,(A.near i).2.1.trans h,
    (A.near i).2.2.1.trans h,(A.near i).2.2.2.trans h⟩
  contraction := A.contraction
  value := A.value

/-- For each matrix neighborhood and large coefficient c select a
realized contraction whose coarse remainder has norm coefficient 2/c. -/
def LowOperators : Prop :=
  ∀ δ c : ℝ, 0 < δ → δ ≤ 1/10 → 1 ≤ c →
    ∃ T : Op, Nonempty (Acts δ T) ∧ AConclusion T c

end Local

theorem scalar_of_low (h : Local.LowOperators) : ScalarCriterion := by
  intro δ e hd he
  obtain ⟨s,c,hs,hδ,hd',hc,hce⟩ := Local.tolerance hd he
  obtain ⟨T,⟨A⟩,hT⟩ := h s c hs hd' hc
  exact Local.to_scalar he hc hce (A.relax hδ) hT

end Gap
