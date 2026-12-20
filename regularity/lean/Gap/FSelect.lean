import Gap.Base
import Mathlib.Data.Nat.Sqrt

/-! Selecting a common color and retaining a fixed fraction of the prime. -/

namespace Gap.F

/-- Select a largest color class, with an enumeration recording distinct inputs. -/
theorem select {T : Type} [Fintype T] (m : ℕ) (color : T → Fin m) (hm : 0 < m) :
    ∃ k : ℕ, Fintype.card T ≤ m * k ∧
      ∃ e : Fin k ↪ T, ∀ i j, color (e i) = color (e j) := by
  classical
  let size (a : Fin m) := Fintype.card {x : T // color x = a}
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ size hne
  let g : Fin (size a) ≃ {x : T // color x = a} := (Fintype.equivFin _).symm
  refine ⟨size a, ?_, g.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  · calc
      Fintype.card T = ∑ b : Fin m, size b := by
        rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv color), Fintype.card_sigma]
      _ ≤ ∑ _b : Fin m, size a := Finset.sum_le_sum ha
      _ = m * size a := by simp
  · intro i j
    exact (g i).property.trans (g j).property.symm

theorem prime_size {p : ℕ} (hp : 64 ≤ p) :
    1 ≤ Nat.sqrt p ∧ (Nat.sqrt p)^2 ≤ p ∧ p ≤ 4 * (Nat.sqrt p)^2 := by
  have hs : 0 < Nat.sqrt p := Nat.sqrt_pos.mpr (by omega)
  refine ⟨hs, Nat.sqrt_le' p, (Nat.lt_succ_sqrt' p).le.trans ?_⟩
  calc
    _ ≤ (2 * Nat.sqrt p)^2 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by rw [mul_pow]; rfl

theorem card_low {p s m k N : ℕ} (hm : 0 < m) (h1 : p ≤ 4 * s^2)
    (h2 : s^2 ≤ 8 * N) (h3 : N ≤ m * k) :
    (1 / (32 * (m : ℝ))) * p ≤ (k : ℝ) := by
  have hn : p ≤ 32 * (m * k) := by omega
  have hr : (p : ℝ) ≤ 32 * ((m : ℝ) * (k : ℝ)) := by exact_mod_cast hn
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  exact hr.trans_eq (by ring)

end Gap.F
