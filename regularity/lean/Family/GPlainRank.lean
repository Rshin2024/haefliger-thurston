import Family.GRankCore

/-! # Rank transfer on the independent path-fiber presentation -/
noncomputable section
namespace HTFamily.G
open Cardinal CategoryTheory
open scoped Topology

abbrev Singular (X : Type) [TopologicalSpace X] (k : ℕ) :=
  ↥((TopCat.toSSet.obj (TopCat.of X)).homology (ModuleCat.of ℤ ℤ) k)

private theorem sing_rank_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (k : ℕ) (e : X ≃ₜ Y) : Module.rank ℤ (Singular X k) = Module.rank ℤ (Singular Y k) := by
  let i : TopCat.of X ≅ TopCat.of Y := TopCat.isoOfHomeo e
  let j := (SSet.homologyFunctor (ModuleCat.of ℤ ℤ) k).mapIso (TopCat.toSSet.mapIso i)
  exact j.toLinearEquiv.rank_eq

theorem plain_rank_of_reflection (d : ℕ) [NeZero d]
    (hr : @Reflects (reg d) (2*d) (2*d+1)) :
    Module.rank ℤ (Singular (Space d) (2*d+2)) = 2 ^ ℵ₀ := by
  let _ := reg d
  exact (sing_rank_eq (2*d+2) (PlainFiniteHaefliger.fiberHomeo (2*d))).trans
    (singular_rank_of_reflection d hr)

theorem free_of_reflection {d : ℕ} [NeZero d] (x : Space d)
    (hr : @Reflects (reg d) (2*d) (2*d+1)) :
    ∃ L : ((ℕ → Bool) →₀ ℤ) →ₗ[ℤ] Additive (π_ (2*d+2) (Space d) x),
      Function.Injective L := by
  obtain ⟨v,hv⟩ := pi_independent x hr
  exact ⟨Finsupp.linearCombination ℤ v,hv⟩

end HTFamily.G
