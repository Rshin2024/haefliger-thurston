import Family.Base
import FiniteDirect.StripHomology
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.SetTheory.Cardinal.Finsupp

/-!
# Upper bounds on the cardinalities of the four degree-two homology groups

Diffeomorphisms and families of diffeomorphisms are determined by countably many
rational comparisons. The same bound passes to chains, cycles and homology.
-/
noncomputable section
namespace HTFamily.M
open Cardinal CategoryTheory FiniteOrderTools

theorem countable_bound : ℵ₀ ≤ #(ℕ → Bool) :=
  aleph0_le_mk _

theorem binary_card : #(ℕ → Bool) = 2 ^ ℵ₀ := by
  rw [mk_arrow, mk_bool, mk_nat, lift_id, lift_id]

theorem continuous_card {d : ℕ} [NeZero d] {X A : Type} [TopologicalSpace X]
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

theorem finsupp_card {A : Type} (R : Type) [Zero R] [Infinite R] [Countable R]
    (ha : #A ≤ #(ℕ → Bool)) : #(A →₀ R) ≤ #(ℕ → Bool) := by
  cases isEmpty_or_nonempty A with
  | inl h => exact mk_le_aleph0.trans countable_bound
  | inr h =>
    rw [mk_finsupp_of_infinite']
    exact max_le ha (mk_le_aleph0.trans countable_bound)


section
variable (R : Type) [CommRing R] [Infinite R] [Countable R]

omit [Infinite R] [Countable R] in
private theorem short_card {A : ModuleCat.{0} R}
    (S : ShortComplex (ModuleCat.{0} R)) (iso : A ≅ S.homology) :
    #↥A ≤ #↥S.X₂ := by
  let L := LinearMap.range S.moduleCatToCycles
  let e : (LinearMap.ker S.g.hom ⧸ L) ≃ₗ[R] A :=
    (iso ≪≫ S.moduleCatHomologyIso).toLinearEquiv.symm
  have h : Function.Surjective (e ∘ L.mkQ) := e.surjective.comp L.mkQ_surjective
  exact (mk_le_of_surjective h).trans
    (mk_le_of_injective (f := fun z : LinearMap.ker S.g.hom => z.val) Subtype.val_injective)

theorem simplicial_homology_card (X : FiniteOrderTools.Strip.Obj)
    (h : #(X.simplex 2) ≤ #(ℕ → Bool)) :
    #↥(X.simplicial.homology (ModuleCat.of R R) 2) ≤ #(ℕ → Bool) := by
  let C := X.simplicial.chainComplex (ModuleCat.of R R)
  let e : ModuleCat.of R (X.simplex 2 →₀ R) ≅ C.X 2 :=
    (ModuleCat.finsuppCoconeIsColimit R R (X.simplex 2)).coconePointUniqueUpToIso
      (X.simplicial.isColimitChainComplexXCofan (ModuleCat.of R R) 2)
  refine (short_card R (C.sc' 3 2 1)
    (C.homologyIsoSc' 3 2 1 (ComplexShape.prev_eq' _ rfl)
      (ComplexShape.next_eq' _ rfl))).trans ?_
  exact (mk_le_of_surjective e.toLinearEquiv.surjective).trans (finsupp_card R h)

end

theorem rank_continuum {R V : Type} [Semiring R] [Nontrivial R] [AddCommMonoid V]
    [Module R V] (h : #V ≤ #(ℕ → Bool))
    (hi : ∃ v : (ℕ → Bool) → V, LinearIndependent R v) :
    Module.rank R V = 2 ^ ℵ₀ := by
  obtain ⟨v,hv⟩ := hi
  rw [← binary_card]
  exact le_antisymm ((rank_le_card R V).trans h) hv.cardinal_le_rank

end HTFamily.M

