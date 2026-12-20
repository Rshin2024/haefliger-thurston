import Pair.Profile

/-!
# Longitudinal tensors are scalar multiples of the frequency power

Replace the slots of a multi-index one at a time by a common coordinate.
The product identity uses no division. Only the final choice of scalar
requires the selected coordinate to be nonzero.
-/

namespace HTPair

variable {d : Shape} {ξ : E d} {v : Tensor d}

theorem Longitudinal.coordinate (hv : Longitudinal ξ v) (j : I d) (i : Ind d) :
    ξ j ^ d.d * v i = power ξ i * v (fun _ => j) := by
  let changeSlots (s : Finset (Fin d.d)) : Ind d := fun l => if l ∈ s then j else i l
  have h (s : Finset (Fin d.d)) :
      ξ j ^ s.card * v i = (∏ l ∈ s, ξ (i l)) * v (changeSlots s) := by
    induction s using Finset.induction_on with
    | empty => simp [changeSlots]
    | @insert l s hl ih =>
      have e : Function.update (changeSlots s) l j = changeSlots (insert l s) := by
        funext t
        by_cases ht : t = l
        · subst t
          simp [changeSlots]
        · simp [changeSlots,ht]
      have step := hv (changeSlots s) l j
      rw [e,show changeSlots s l = i l by simp [changeSlots,hl]] at step
      rw [Finset.card_insert_of_notMem hl,Finset.prod_insert hl,pow_succ',
        mul_assoc,ih,mul_left_comm (ξ j),step,← mul_assoc,mul_comm _ (ξ (i l))]
  simpa [power,changeSlots] using h Finset.univ

theorem Longitudinal.scalar (hv : Longitudinal ξ v) (hξ : ξ ≠ 0) :
    ∃ c : ℝ, v = c • power ξ := by
  obtain ⟨j,hj⟩ : ∃ j : I d, ξ j ≠ 0 := by
    by_contra! h
    exact hξ (PiLp.ext h)
  refine ⟨v (fun _ => j) / ξ j ^ d.d,?_⟩
  funext i
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ hj)]
  simpa only [mul_comm] using hv.coordinate j i

end HTPair
