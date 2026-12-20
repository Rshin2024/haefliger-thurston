import Family.SQuad
import Family.SCompact
import Family.SStrip
import Family.SCost

/-! A single finite angular list works simultaneously for all admissible
ellipsoids and every direction of a thin equatorial band. -/
noncomputable section
namespace HTFamily

theorem s_angular (d : ℕ) [NeZero d] {C ε : ℝ} (hC : 1 ≤ C) (he : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (θ : Ω → SDir d),
        (∀ A : Matrix d, MatOK C A → |avg (fun i => sameCost A (θ i).val)| ≤ ε) ∧
        ∀ z : SDir d, avg (fun i => sCap τ z (θ i)) ≤ 2*ε := by
  obtain ⟨K,hK,hm,hcost⟩ := s_compact d hC
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  obtain ⟨τ,ht,ht',hc⟩ := strip_small d he
  let f (p : ↥K ⊕ SDir d) (x : SDir d) :=
    Sum.elim (fun y : ↥K × SDir d => sameCost y.1.val y.2.val)
      (fun y : SDir d × SDir d => sCap τ y.1 y.2)
      (Homeomorph.sumProdDistrib (p,x))
  have hs : Continuous (fun y : SDir d × SDir d => sCap τ y.1 y.2) := by
    unfold sCap
    fun_prop
  have hf : Continuous (Function.uncurry f) :=
    (hcost.sumElim hs).comp Homeomorph.sumProdDistrib.continuous
  obtain ⟨Ω, hΩ, hne, θ, hθ⟩ := squad f hf he
  refine ⟨τ, ht, ht', Ω, hΩ, hne, θ, ?_, ?_⟩
  · intro A hA
    have q := hθ (.inl ⟨A, hm A hA⟩)
    change |avg (fun i => sameCost A (θ i).val) -
      sAvg (fun x : SDir d => sameCost A x.val)| ≤ ε at q
    rwa [cost_zero hA, sub_zero] at q
  intro z
  have q := hθ (.inr z)
  change |avg (fun i => sCap τ z (θ i)) - sAvg (sCap τ z)| ≤ ε at q
  linarith only [(abs_le.mp q).2, hc z]

end HTFamily
