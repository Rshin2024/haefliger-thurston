import Disproof.WBase

namespace HTNegative.P

/-- Replacing one coordinate by an independent uniform draw preserves the average. -/
theorem avg_refresh {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]
    (f : (I → Ω) → ℝ) (i : I) :
    avg (fun x : I → Ω => avg (fun a => f (Function.update x i a))) = avg f := by
  let swap : (I → Ω) × Ω → (I → Ω) × Ω :=
    fun z => (Function.update z.1 i z.2, z.1 i)
  have hs : Function.Involutive swap := by
    rintro ⟨x, a⟩
    simp only [swap, Function.update_self, Function.update_idem, Function.update_eq_self]
  have h := Fintype.sum_equiv (Equiv.mk swap swap hs hs)
    (fun z => f (Function.update z.1 i z.2)) (fun z => f z.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold avg
  congr 1
  rw [← Finset.sum_div, h, Finset.sum_div]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hc]

end HTNegative.P
