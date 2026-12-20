import Orbit.SBase

/-! Resampling one coordinate preserves the uniform grid law. -/

noncomputable section
namespace HTOrbit.S

theorem avg_update {d : Shape} {m : ℕ} [NeZero m] (f : Sample d m → ℝ) (j : I d) :
    avg f = avg (fun v : Sample d m => avg (fun l : Fin m => f (Function.update v j l))) := by
  let swap (t : Sample d m × Fin m) := (Function.update t.1 j t.2, t.1 j)
  have hs : Function.Involutive swap := by
    intro t
    simp [swap, Function.update_idem]
  let e : Equiv.Perm (Sample d m × Fin m) := ⟨swap, swap, hs, hs⟩
  have he := Equiv.sum_comp e (fun t : Sample d m × Fin m => f t.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  have hm : (Fintype.card (Fin m) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold avg
  rw [← Finset.sum_div]
  change _ = ((∑ v : Sample d m, ∑ l : Fin m, f (e (v, l)).1) / _) / _
  rw [he]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [mul_div_cancel_left₀ _ hm]

end HTOrbit.S
