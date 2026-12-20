import Peak.APowerCore
import Peak.APowerCoeff
import Peak.ASelect

/-! One positive-mass mask controls all prescribed power sums. -/
noncomputable section
namespace Peak.A
open scoped Classical

variable {d : Shape}

theorem select_power {m C : ℝ} (hm : 0 < m) (hc : 1 ≤ C)
    (H : Finset (Maps d)) (hH : ∀ g ∈ H, uniformD g) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {ι L : Type} [Fintype ι] [Fintype L] {P : Packet d ι L}
      {f A e}, TestOK f A e m C P → ∃ l : L, 0 < mass P l ∧
        ∀ g ∈ H, ∀ i : Fin d.p,
          (∑ a, if P.rep l a = a then |coeff P l g i a| ^ d.p else 0) ≤ B := by
  obtain ⟨D, hD, hs⟩ := select_energy hm hc H hH
  let k (g : H) : ℝ := (coeff_bound hc (hH g g.property)).choose
  obtain ⟨R,hR⟩ := (Set.finite_range k).bddAbove
  let K := max D R
  have hDK : D ≤ K := le_max_left _ _
  have hK := hD.trans hDK
  refine ⟨K ^ (d.p - 2) * D, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK) hD, ?_⟩
  intro ι L _ _ P f A e h
  obtain ⟨l, hp, hd⟩ := hs h
  refine ⟨l, hp, ?_⟩
  intro g hg i
  have hcost := hd g hg i
  apply le_trans _ (mul_le_mul_of_nonneg_left hcost
    (pow_nonneg (zero_le_one.trans hK) (d.p - 2)))
  apply power_le_cost h l g i hK (hcost.trans hDK)
  intro a ha
  have hsmall := (coeff_bound hc (hH g hg)).choose_spec.2 h l i a (Or.inr ha)
  have hk : k ⟨g,hg⟩ ≤ K := (hR (Set.mem_range_self _)).trans (le_max_right _ _)
  exact hsmall.trans (mul_le_mul_of_nonneg_right hk (h.pos l a).le)

end Peak.A

