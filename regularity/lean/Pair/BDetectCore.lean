import Pair.BBase
import Mathlib.Tactic.Linarith

/-! Normalization of a scalar two-cocycle on the two ordered witness letters. -/
noncomputable section
namespace HTPair.B

variable {G : Type} [Group G] {F : Fin 2 → G} {flatG : G → Prop}

private theorem reverse_of_ne_one (σ : Equiv.Perm (Fin 2)) (h : σ ≠ 1) :
    σ 0 = 1 ∧ σ 1 = 0 := by
  have hn : ¬(σ 0 = 0 ∧ σ 1 = 1) := by
    intro e
    apply h
    apply Equiv.ext
    exact Fin.forall_fin_two.mpr e
  have hi : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  omega

theorem detect_of_pair (v : G → G → ℝ)
    (rule : ∀ g h k, v h k - v (g*h) k + v g (h*k) - v g h = 0)
    (hit : 0 < v (F 0) (F 1)) (miss : v (F 1) (F 0) = 0)
    (vanish : ∀ g h, flatG g ∨ flatG h → v g h = 0) :
    Detect F flatG := by
  let ω := fun b : Fin 2 → G => v (b 0) (b 1) / v (F 0) (F 1)
  refine ⟨ω, ?_, ?_, ?_⟩
  · intro b
    rw [Fin.sum_univ_four]
    simp only [ω, ← mul_div_assoc, ← add_div]
    apply div_eq_zero_iff.mpr
    left
    change (-1:ℝ)^0 * v (b 1) (b 2) + (-1:ℝ)^1 * v (b 0 * b 1) (b 2) +
      (-1:ℝ)^2 * v (b 0) (b 1 * b 2) + (-1:ℝ)^3 * v (b 0) (b 1) = 0
    linarith only [rule (b 0) (b 1) (b 2)]
  · intro σ
    by_cases h : σ = 1
    · subst σ
      exact (div_self hit.ne').trans (ite_eq_left rfl).symm
    · obtain ⟨h0,h1⟩ := reverse_of_ne_one σ h
      simp only [ω, Function.comp_apply, h0, h1, miss, zero_div, ite_eq_right h]
  · intro b h
    have hz : flatG (b 0) ∨ flatG (b 1) := Fin.exists_fin_two.mp h
    simp only [ω, vanish _ _ hz, zero_div]

end HTPair.B
