import Gap.QSum

/-! A single alphabet for arbitrarily many dyadic levels. -/
noncomputable section
namespace Gap
open Filter

def Alphabets : Prop :=
  ∀ {δ : ℝ}, 0 < δ → ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ p : ℕ, p.Prime → 64 ≤ p →
    ∃ k : ℕ, c * p ≤ (k : ℝ) ∧ ∃ M : Fin k → Mat ℤ, Letters p M δ

def Moments {I : Type} [Fintype I] (p : ℕ) (M : I → Mat ℤ) (D : ℝ) : Prop :=
  ∃ j₀ : ℕ, ∀ J : ℕ, j₀ ≤ J → ∃ k : ℕ → ℕ,
    (∀ i ∈ Finset.Ico j₀ J, 0 < k i) ∧
    (∑ i ∈ Finset.Ico j₀ J, D^(2*k i) * powerTrace p (2*k i) M ((2:ℝ)^i)) ≤ 1

theorem all_moments (ha : Alphabets) (ht : ∀ᶠ X in atTop, TraceBound X)
    {δ D : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/10) (hD : 1 ≤ D) :
    ∃ (p n : ℕ) (M : Fin n → Mat ℤ), 0 < n ∧ Letters p M δ ∧ Moments p M D := by
  classical
  obtain ⟨c,hc,hc',hw⟩ := ha hδ
  obtain ⟨p,hp,hle,hu,hv,hD'⟩ := Q.prime D c
  obtain ⟨n,hk,M,hM⟩ := hw p hp hle
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hn : 0 < n := by exact_mod_cast (mul_pos hc hp').trans_le hk
  have hn' : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [← Fintype.card_fin n] at hk
  have h := Q.dyadic_bound ht hM hδ hδ' hc hc' hk hD hu hv hD'
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (h.and Q.tail)
  refine ⟨p,n,M,hn,hM,j₀,?_⟩
  intro J hj
  have all (i : ℕ) : ∃ k : ℕ, 0 < k ∧
      (j₀ ≤ i → D^(2*k) * powerTrace p (2*k) M ((2:ℝ)^i) ≤ (Q.q⁻¹)^i) := by
    by_cases hi : j₀ ≤ i
    · obtain ⟨k, a, b⟩ := (h₀ i hi).1
      exact ⟨k, a, fun _ => b⟩
    · exact ⟨1, Nat.one_pos, fun h' => (hi h').elim⟩
  choose k a b using all
  refine ⟨k,fun i _ => a i,?_⟩
  exact (Finset.sum_le_sum fun i hi => b i (Finset.mem_Ico.mp hi).1).trans
    ((h₀ j₀ le_rfl).2 J hj)

#print axioms all_moments

end Gap
