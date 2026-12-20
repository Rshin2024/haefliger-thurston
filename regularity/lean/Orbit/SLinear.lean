import Orbit.SComponent
import Mathlib.Tactic.Ring

namespace HTOrbit.S

/-- Holding the other coordinates fixed makes the phase affine in the sample index. -/
theorem linear_freq {d : Shape} {m : ℕ} [NeZero m] (δ L : ℝ) (i j : I d)
    (z : E d) (v : Sample d m) :
    ∃ a : ℝ, ∀ l : Fin m, L * inner ℝ (vec δ i (Function.update v j l)) z =
      a + (l.val : ℝ) * ((L * δ * z j) / (m : ℝ)) := by
  let rest := ∑ k ∈ Finset.univ.erase j, ((v k).val / (m : ℝ)) • basis k
  have hs (l : Fin m) :
      (∑ k : I d, ((Function.update v j l k).val / (m : ℝ)) • basis k) =
      (l.val / (m : ℝ)) • basis j + rest := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  refine ⟨L * inner ℝ (vec δ i (Function.update v j 0)) z, ?_⟩
  intro l
  rw [vec, vec, hs l, hs 0, Fin.val_zero, Nat.cast_zero, zero_div, zero_smul, zero_add]
  simp only [inner_add_left, real_inner_smul_left, inner_basis]
  ring

end HTOrbit.S
