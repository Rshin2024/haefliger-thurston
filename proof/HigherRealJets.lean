import HigherRealArityFinite

/-!
# Uniform weighted vanishing for the actual jet quotients

A single constant for the chosen pair of support levels works for
every set of formal jet labels, every target lower exponent and both
upper-cutoff tests. The conclusion concerns the discrete exponent
quotient Lie algebras via their graded Slice models.
-/

noncomputable section
namespace HaefligerThurston

open WeightedCE WeightedCE.Grading Sharp

namespace WeightedCE.Grading.GradedMap
variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {G : Grading L} {D : Grading M} (F : GradedMap G D)
    {a N : ℤ} {k : ℕ} {z : E L}

lemma send_band (hz : z ∈ G.band a N k) : F.chain z ∈ D.band a N k := by
  obtain ⟨v,hv,rfl⟩ := hz
  exact ⟨_,F.send_pos hv,(F.commutes_cut N hv).symm⟩

lemma send_boundary (ha : 0 ≤ a) (hz : z ∈ G.band a N k) :
    D.bd N (F.chain z) = F.chain (G.bd N z) := by
  rw [bd,LinearMap.comp_apply,bd,LinearMap.comp_apply,F.commutes_cut N (d_pos ha (band_pos hz))]
  exact congrArg (D.cut N) (F.lie.chain (pos_degree (band_pos hz)))

end WeightedCE.Grading.GradedMap

namespace Jets.Supports

variable {A R : Type} [CommRing A] [Algebra ℚ A] [DecidableEq R] [Fintype R]
    (D : Supports R A) {s t : ℝ}

lemma via_countable (hs : 0 ≤ s) (h : s<t) {a b N U k : ℕ}
    (hba : b ≤ a) (hUN : U ≤ N)
    (kill : Kills (projected (D.inclusion ℕ hs h) hba hUN) k) (J : Type) :
    Kills (projected (D.inclusion J hs h) hba hUN) k := by
  have kill' := ((D.inclusion ℕ hs h).projection_iff (ha:=Int.natCast_nonneg a)
    (hb:=Int.natCast_nonneg b) (Int.ofNat_le.mpr hba) (Int.ofNat_le.mpr hUN) k).mp kill
  apply ((D.inclusion J hs h).projection_iff (ha:=Int.natCast_nonneg a)
    (hb:=Int.natCast_nonneg b) (Int.ofNat_le.mpr hba) (Int.ofNat_le.mpr hUN) k).mpr
  intro z hz hc
  obtain ⟨f,g,he⟩ := D.through_countable s z
  obtain ⟨y,hy,ey⟩ := kill' _ ((D.change f s).send_band hz)
    (by rw [GradedMap.send_boundary _ (Int.natCast_nonneg a) hz,hc,map_zero])
  refine ⟨_,(D.change g t).send_band hy,?_⟩
  rw [GradedMap.send_boundary _ (Int.natCast_nonneg b) hy,ey,
    GradedMap.commutes_cut _ _ ((D.inclusion ℕ hs h).send_pos
      ((D.change f s).send_pos (band_pos hz))),change_chain,he]

theorem all_arities (hs : 0 ≤ s) (hst : s<t) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (J : Type) (b a N U k : ℕ),
      Bounds K a b N U k → k ≤ Fintype.card R →
      ∀ (hba : b ≤ a) (hUN : U ≤ N),
        Kills (projected (D.inclusion J hs hst) hba hUN) k := by
  obtain ⟨K,hK,e⟩ := D.one_arity ℕ hs hst
  exact ⟨K,hK,fun J b a N U k h hk hba hUN =>
    D.via_countable hs hst hba hUN (e b a N U k h hk hba hUN) J⟩

end Jets.Supports

namespace Width

/-- The weighted CE conclusion for the smooth shrinking-support family,
with every exponent and every arity quantified after the constant K. -/
theorem weighted_vanishing (R : Type) [DecidableEq R] [Fintype R] {s t : ℝ}
    (hs : 0 ≤ s) (hst : s<t) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (J : Type) (b a N U k : ℕ),
      1 ≤ b → (K+1)*b ≤ a → 1 ≤ k → k ≤ Fintype.card R → 1 ≤ U →
      (k*(U-1) < N ∨ U+K*b ≤ N) →
      ∀ (hba : b ≤ a) (hUN : U ≤ N),
        Kills (projected ((system R).inclusion J hs hst) hba hUN) k := by
  obtain ⟨K,hK,e⟩ := (system R).all_arities hs hst
  exact ⟨K,hK,fun J b a N U k hb ha hk hkn hU h =>
    e J b a N U k ⟨hb,ha,hk,hU,h⟩ hkn⟩

end Width
end HaefligerThurston
