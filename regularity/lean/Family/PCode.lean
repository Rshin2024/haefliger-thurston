import Family.PBasis
import Family.WBase

noncomputable section
namespace HTFamily.P

variable {d : ℕ}

/-- The quantized values and first derivatives of two maps, and one weight, at each site. -/
abbrev ProbeCode (d m k : ℕ) :=
  (I d → Fin m) →
    (Option (I d) → I d → Fin k) × (Option (I d) → I d → Fin k) × Fin k

def probeCode {m k : ℕ} {C : ℝ} (sites : (I d → Fin m) → E d)
    (q : ℝ → Fin k) (p : ProbeCfg d C) : ProbeCode d m k :=
  fun j => (fun a i => q (jet p.g (sites j) a i),
            fun a i => q (jet p.h (sites j) a i), q (p.w (sites j)))

lemma probeCode_card (m k : ℕ) :
    Fintype.card (ProbeCode d m k) = k ^ (slots d * m^(2*d)) := by
  simp only [ProbeCode, I, Fintype.card_fun, Fintype.card_prod, Fintype.card_option,
    Fintype.card_fin, slots, ← pow_mul, ← pow_succ, ← pow_add]
  congr 1
  ring

/-- Choose one actual probe from each nonempty code class. -/
theorem probe_representatives {C : ℝ} {m k : ℕ} (F : ProbeCfg d C → ProbeCode d m k) :
    ∃ S : Finset (ProbeCfg d C), S.card ≤ k ^ (slots d * m^(2*d)) ∧
      ∀ p : ProbeCfg d C, ∃ q ∈ S, F p = F q := by
  classical
  let R := Set.range F
  have hs (i : R) : ∃ p, F p = i.val := i.property
  choose s es using hs
  refine ⟨Finset.univ.image s, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← probeCode_card (d := d)]
    exact Fintype.card_le_of_injective (Subtype.val : R → ProbeCode d m k)
      Subtype.val_injective
  intro p
  let i : R := ⟨F p, p, rfl⟩
  exact ⟨s i, Finset.mem_image_of_mem s (Finset.mem_univ i), (es i).symm⟩

end HTFamily.P
