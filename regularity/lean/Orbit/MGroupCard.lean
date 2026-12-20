import Orbit.Base
import Family.MCard
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-! The continuum bounds positive-degree group homology by bounding
finite tuples, then finitely supported chains and their subquotients. -/
noncomputable section
namespace HTOrbit.M
open Cardinal CategoryTheory

private theorem continuous_card {d : Shape} {X A : Type} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X]
    (f : A → X → E d) (hf : ∀ a, Continuous (f a)) (hi : Function.Injective f) :
    #A ≤ #(ℕ → Bool) := by
  obtain ⟨s,hd⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ × I d × ℚ)
  let bits (a : A) (j : ℕ × I d × ℚ) : Bool :=
    decide (f a (s j.1) j.2.1 < (j.2.2 : ℝ))
  refine mk_le_of_injective (f := fun a => bits a ∘ e) ?_
  intro a b hab
  apply hi
  apply hd.equalizer (hf a) (hf b)
  funext n
  apply PiLp.ext
  intro i
  have h (q : ℚ) : f a (s n) i < q ↔ f b (s n) i < q := by
    obtain ⟨k,hk⟩ := he (n,i,q)
    have hq : bits a (e k) = bits b (e k) := congrFun hab k
    rw [hk] at hq
    simpa [bits] using hq
  change f a (s n) i = f b (s n) i
  rcases lt_trichotomy (f a (s n) i) (f b (s n) i) with hlt|heq|hgt
  · obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hlt
    exact (h₂.not_ge ((h q).mp h₁).le).elim
  · exact heq
  · obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hgt
    exact (h₂.not_ge ((h q).mpr h₁).le).elim

private theorem short_card {R : Type} [CommRing R] {A : ModuleCat.{0} R}
    (S : ShortComplex (ModuleCat.{0} R)) (iso : A ≅ S.homology) :
    #↥A ≤ #↥S.X₂ := by
  let L := LinearMap.range S.moduleCatToCycles
  let e : (LinearMap.ker S.g.hom ⧸ L) ≃ₗ[R] A :=
    (iso ≪≫ S.moduleCatHomologyIso).toLinearEquiv.symm
  have h : Function.Surjective (e ∘ L.mkQ) := e.surjective.comp L.mkQ_surjective
  exact (mk_le_of_surjective h).trans
    (mk_le_of_injective (f := fun z : LinearMap.ker S.g.hom => z.val) Subtype.val_injective)

theorem group_card {d : Shape} {S : Subgroup (D d)}
    (h : ∀ f : S, Continuous (f.val : E d → E d))
    (R : Type) [CommRing R] [Infinite R] [Countable R] (p : ℕ) :
    #↥(groupHomology (Rep.trivial R ↥S R) (p+1)) ≤ #(ℕ → Bool) := by
  have hs : #↥S ≤ #(ℕ → Bool) :=
    continuous_card (fun f : S => (f.val : E d → E d)) h
      (fun _ _ he => Subtype.ext (Equiv.ext (congrFun he)))
  have ht : #(Fin (p+1) → ↥S) ≤ #(ℕ → Bool) := by
    rw [mk_arrow, lift_id, lift_id]
    exact (power_le_power_right hs).trans (Cardinal.pow_le HTFamily.M.countable_bound mk_lt_aleph0)
  let C := groupHomology.inhomogeneousChains (Rep.trivial R ↥S R)
  refine (short_card (C.sc' (p+2) (p+1) p)
    (C.homologyIsoSc' (p+2) (p+1) p (ComplexShape.prev_eq' _ rfl)
      (ComplexShape.next_eq' _ rfl))).trans ?_
  exact HTFamily.M.finsupp_card R ht

end HTOrbit.M
