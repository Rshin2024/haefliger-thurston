import Disproof.Defs

namespace HTNegative.M

private theorem signal_reindex {u : Seq} (hu : signal u) (ψ : ℕ → ℕ) : signal (u ∘ ψ) := by
  obtain ⟨hcont, C, hC, hb, hs⟩ := hu
  exact ⟨fun n => hcont (ψ n), C, hC, fun n => hb (ψ n), fun n => hs (ψ n)⟩

private theorem uniformD_reindex {f : Maps} (hf : uniformD f) (ψ : ℕ → ℕ) :
    uniformD (f ∘ ψ) := by
  obtain ⟨C, hC, hb⟩ := hf
  exact ⟨C, hC, fun n => hb (ψ n)⟩

private theorem lip_reindex {w : Seq} (hw : lip w) (ψ : ℕ → ℕ) : lip (w ∘ ψ) := by
  obtain ⟨C, hC, hb, hl⟩ := hw
  exact ⟨C, hC, fun n => hb (ψ n), fun n => hl (ψ n)⟩

/-- Extend each tester to the full sequence by precomposition with a left inverse. -/
theorem waves_subseq {u v : Seq} (h : Waves u v) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Waves (u ∘ φ) (v ∘ φ) := by
  let ψ := Function.invFun φ
  have back : ∀ n, ψ (φ n) = n := Function.leftInverse_invFun hφ.injective
  refine ⟨signal_reindex h.left φ, signal_reindex h.right φ, ?_, ?_, ?_, ?_⟩
  · intro f g hf hg w hw
    have ht := h.same (f ∘ ψ) (g ∘ ψ) (uniformD_reindex hf ψ) (uniformD_reindex hg ψ)
      (w ∘ ψ) (lip_reindex hw ψ)
    refine (ht.comp hφ.tendsto_atTop).congr fun n => ?_
    simp only [Function.comp_apply, corr, back]
  · intro f g hf hg w hw
    have ht := h.cross (f ∘ ψ) (g ∘ ψ) (uniformD_reindex hf ψ) (uniformD_reindex hg ψ)
      (w ∘ ψ) (lip_reindex hw ψ)
    refine (ht.comp hφ.tendsto_atTop).congr fun n => ?_
    simp only [Function.comp_apply, corr, back]
  · intro w hw
    have ht := h.weakL (w ∘ ψ) (lip_reindex hw ψ)
    refine (ht.comp hφ.tendsto_atTop).congr fun n => ?_
    simp only [Function.comp_apply, back]
  · intro w hw
    have ht := h.weakR (w ∘ ψ) (lip_reindex hw ψ)
    refine (ht.comp hφ.tendsto_atTop).congr fun n => ?_
    simp only [Function.comp_apply, back]

/-- Both eventual energy bounds persist along every strictly increasing subsequence. -/
theorem near_subseq {u v : Seq} {f g : Maps} (h : Near f g u v) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : Near (f ∘ φ) (g ∘ φ) (u ∘ φ) (v ∘ φ) := by
  obtain ⟨a, ha, he⟩ := h.nonzero
  exact ⟨⟨a, ha, hφ.tendsto_atTop.eventually he⟩, hφ.tendsto_atTop.eventually h.close⟩

end HTNegative.M
