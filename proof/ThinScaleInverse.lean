import ThinScaleReciprocal

/-!
# Fixed-order control of all inverse derivatives from a slope bound
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Line
open Rapid Real Set
open scoped ContDiff

variable {I : Type} {A b : I → ℝ} {F : I → Spatial ℝ}
  {f g : ℝ → ℝ} {n : ℕ} {x c d : ℝ}

lemma composite (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : At (deriv f) (n+1) (g x) c) (hd : At (deriv g) n x d) :
    At (deriv f ∘ g) (n+1) x ((n+1).factorial * c * (d+1)^(n+1)) := by
  intro j hj
  have hg' (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ j) :
      ‖iteratedFDeriv ℝ k g x‖ ≤ (d+1)^k := by
    apply le_trans _ (le_self_pow₀ (le_add_of_nonneg_left hd.nonneg) (by omega : k ≠ 0))
    cases k with
    | zero => omega
    | succ k =>
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ',
        ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (hd k (by omega)).trans (le_add_of_nonneg_right zero_le_one)
  apply (norm_iteratedFDeriv_comp_le (n:=j) (smooth_deriv hf) hg (by simp) x
    (hc.mono hj le_rfl) hg').trans
  have hl : (j.factorial:ℝ) ≤ (n+1).factorial := by exact_mod_cast Nat.factorial_le hj
  exact mul_le_mul (mul_le_mul_of_nonneg_right hl hc.nonneg)
    (pow_le_pow_right₀ (le_add_of_nonneg_left hd.nonneg) hj)
    (pow_nonneg (add_nonneg hd.nonneg zero_le_one) _) (mul_nonneg (Nat.cast_nonneg _) hc.nonneg)

lemma inverse_order (ha : ∀ i, 0 ≤ A i) (h : Jets A (fun _ => univ) (fun i => ⇑(F i).perm))
    (hb : Moderate A b) (h₁ : ∀ i x, ‖deriv (F i).perm.symm x‖ ≤ b i) (n : ℕ) :
    ∃ d : I → ℝ, Moderate A d ∧ ∀ i x, At (deriv (F i).perm.symm) n x (d i) := by
  induction n with
  | zero =>
    refine ⟨b,hb,?_⟩
    intro i x j hj
    rw [show j=0 by omega,norm_iteratedFDeriv_zero]
    exact h₁ i x
  | succ n ih =>
    obtain ⟨d,hd,he⟩ := ih
    obtain ⟨c,hc,hf⟩ := h.bound (n+1)
    have hC := ((Moderate.const A (Nat.cast_nonneg (α:=ℝ) (n+1).factorial)).mul hc).mul
      ((hd.add_one ha).pow (n+1))
    have hD := hb.mul (((Moderate.const A (mass_nn n)).mul hC).mul hd)
    refine ⟨_,moderate_add hd hD ha,?_⟩
    intro i x j hj
    by_cases eq : j=n+1
    · rw [eq]
      apply le_add_of_nonneg_of_le (hd.1 i)
      have k := composite (F i).smooth (F i).inverse
        (deriv_bound (hf i _ (mem_univ ((F i).perm.symm x)))) (he i x)
      exact reciprocal ((smooth_deriv (F i).smooth).comp (F i).inverse)
        (smooth_deriv (F i).inverse) (inverse_eq _) k (he i x) (h₁ i x)
    exact (he i x j (by omega)).trans (le_add_of_nonneg_right (hD.1 i))

theorem inverse_jets (ha : ∀ i, 0 ≤ A i) (h : Jets A (fun _ => univ) (fun i => ⇑(F i).perm))
    (hb : Moderate A b) (h₁ : ∀ i x, ‖deriv (F i).perm.symm x‖ ≤ b i) :
    Jets A (fun _ => univ) (fun i => ⇑(F i).perm.symm) := by
  refine ⟨fun i => (F i).inverse,?_⟩
  intro n
  obtain ⟨d,hd,he⟩ := inverse_order ha h hb h₁ n
  refine ⟨d,hd,?_⟩
  intro i x _ j hj
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ',
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact he i x j hj

lemma inverse_slope (F : Spatial ℝ) {d : ℝ} (hd : 0 < d) (he : ∀ x, d ≤ deriv F.perm x)
    (x : ℝ) : ‖deriv F.perm.symm x‖ ≤ d⁻¹ := by
  have e := congrFun (inverse_eq F) x
  change deriv F.perm (F.perm.symm x) * deriv F.perm.symm x = 1 at e
  have k := he (F.perm.symm x)
  rw [show deriv F.perm.symm x = (deriv F.perm (F.perm.symm x))⁻¹ from
    (inv_eq_of_mul_eq_one_right e).symm,norm_inv,Real.norm_of_nonneg (hd.le.trans k)]
  simpa only [one_div] using one_div_le_one_div_of_le hd k

end HaefligerThurston.ThinArray.Internal.Line
