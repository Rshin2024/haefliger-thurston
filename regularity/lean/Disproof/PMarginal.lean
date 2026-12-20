import Disproof.PSwap

/-! Marginals of the uniform distribution on a finite product. -/
noncomputable section
namespace HTNegative

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]

theorem wave_avg_one (i : I) (f : Ω → ℝ) :
    avg (fun x : I → Ω => f (x i)) = avg f := by
  have h := P.avg_refresh (fun x : I → Ω => f (x i)) i
  simp only [Function.update_self] at h
  have hn : (Fintype.card (I → Ω) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← h, avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hn]

theorem wave_avg_two {i j : I} (hij : i ≠ j) (f : Ω → Ω → ℝ) :
    avg (fun x : I → Ω => f (x i) (x j)) = avg (fun a => avg (f a)) := by
  have h := P.avg_refresh (fun x : I → Ω => f (x i) (x j)) j
  simp only [Function.update_self, Function.update_of_ne hij] at h
  exact h.symm.trans (wave_avg_one i (fun a => avg (f a)))

theorem wave_avg_mul {i j : I} (hij : i ≠ j) (f g : Ω → ℝ) :
    avg (fun x : I → Ω => f (x i) * g (x j)) = avg f * avg g := by
  rw [wave_avg_two hij (fun a b => f a * g b)]
  simp only [avg, div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

end HTNegative
