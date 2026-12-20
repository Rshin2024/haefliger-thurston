import Family.Base

namespace HTFamily.M

variable {d : ℕ}

private lemma signal_reindex {u : Weight d} (hu : signal u) (ψ : ℕ → ℕ) :
    signal (u ∘ ψ) := by
  obtain ⟨hc, C, hC, hb, hs⟩ := hu
  exact ⟨fun n => hc (ψ n), C, hC, fun n => hb (ψ n), fun n => hs (ψ n)⟩

private lemma good_reindex {u : Probe d} (hu : good u) (ψ : ℕ → ℕ) : good (u ∘ ψ) := by
  obtain ⟨hc, C, hC, hb, hs⟩ := hu
  exact ⟨fun n => hc (ψ n), C, hC, fun n => hb (ψ n), fun n => hs (ψ n)⟩

private lemma uniformD_reindex {a : Maps d} (ha : uniformD a) (ψ : ℕ → ℕ) :
    uniformD (a ∘ ψ) := by
  obtain ⟨C, hC, hb⟩ := ha
  exact ⟨C, hC, fun n => hb (ψ n)⟩

private lemma lip_reindex {w : Weight d} (hw : lip w) (ψ : ℕ → ℕ) : lip (w ∘ ψ) := by
  obtain ⟨C, hC, hb, hl⟩ := hw
  exact ⟨C, hC, fun n => hb (ψ n), fun n => hl (ψ n)⟩

/-- A subsequence still passes all tests. Extend each test by a left inverse
of the indexing function, then read the resulting probes on the subsequence. -/
theorem experiment_subseq {d : ℕ} [NeZero d] {f g : Maps d} {Z : Weight d}
    {T : Fin 2 → Maps d → Probe d} (h : Experiment f g Z T)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ T', Experiment (f ∘ φ) (g ∘ φ) (Z ∘ φ) T' := by
  let ψ := Function.invFun φ
  have back : ∀ n, ψ (φ n) = n := Function.leftInverse_invFun hφ.injective
  let T' : Fin 2 → Maps d → Probe d := fun i a => T i (a ∘ ψ) ∘ φ
  refine ⟨T', ⟨⟨signal_reindex h.scalar φ, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · obtain ⟨c, hc, he⟩ := h.positive
    exact ⟨c, hc, hφ.tendsto_atTop.eventually he⟩
  · intro i a ha
    exact good_reindex (h.regular i (a ∘ ψ) (uniformD_reindex ha ψ)) φ
  · intro i j a b w ha hb hw
    have ht := h.gram i j (a ∘ ψ) (b ∘ ψ) (w ∘ ψ)
      (uniformD_reindex ha ψ) (uniformD_reindex hb ψ) (lip_reindex hw ψ)
    refine (ht.comp hφ.tendsto_atTop).congr fun n => ?_
    simp only [T', Function.comp_apply, test, corr, half, back]
  · intro i a w l ha hw
    have ht := h.weak i (a ∘ ψ) (w ∘ ψ) l (uniformD_reindex ha ψ) (lip_reindex hw ψ)
    refine (ht.comp hφ.tendsto_atTop).congr fun n => ?_
    simp only [T', Function.comp_apply, back]
  · intro i a w b c ha hw hb hc
    have ht := h.rule i (a ∘ ψ) (w ∘ ψ) (b ∘ ψ) (c ∘ ψ)
      (uniformD_reindex ha ψ) (lip_reindex hw ψ) (uniformD_reindex hb ψ)
      (uniformD_reindex hc ψ)
    refine (ht.comp hφ.tendsto_atTop).congr fun n => ?_
    have pair : (a ∘ ψ) * (c ∘ ψ)⁻¹ = (a * c⁻¹) ∘ ψ := rfl
    simp only [T', Function.comp_apply, observe, test, shift, pair, Pi.mul_apply, back]
  · intro ε hε
    exact hφ.tendsto_atTop.eventually (h.left ε hε)
  · intro ε hε
    exact hφ.tendsto_atTop.eventually (h.right ε hε)

end HTFamily.M
