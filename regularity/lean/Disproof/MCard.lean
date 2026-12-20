import Disproof.MGroup
import FiniteDirect.StripHomology
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.SetTheory.Cardinal.Finsupp

/-!
# Upper bounds on the cardinalities of the four degree-two homology groups

Planes and families of diffeomorphisms are determined by countably many
rational comparisons. The same bound passes to chains, cycles and homology.
-/
noncomputable section
namespace HTNegative.M
open Cardinal CategoryTheory FiniteOrderTools

private theorem countable_bound : ℵ₀ ≤ #(ℕ → Bool) :=
  aleph0_le_mk _

theorem binary_card : #(ℕ → Bool) = 2 ^ ℵ₀ := by
  rw [mk_arrow, mk_bool, mk_nat, lift_id, lift_id]

private theorem continuous_card {X A : Type} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X]
    (f : A → X → E) (hf : ∀ a, Continuous (f a)) (hi : Function.Injective f) :
    #A ≤ #(ℕ → Bool) := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ × Fin 2 × ℚ)
  let bits (a : A) (j : ℕ × Fin 2 × ℚ) : Bool :=
    decide (f a (d j.1) j.2.1 < (j.2.2 : ℝ))
  refine mk_le_of_injective (f := fun a => bits a ∘ e) ?_
  intro a b hab
  apply hi
  apply hd.equalizer (hf a) (hf b)
  funext n
  apply PiLp.ext
  intro i
  have h (q : ℚ) : f a (d n) i < q ↔ f b (d n) i < q := by
    obtain ⟨k,hk⟩ := he (n,i,q)
    have hq : bits a (e k) = bits b (e k) := congrFun hab k
    rw [hk] at hq
    simpa [bits] using hq
  change f a (d n) i = f b (d n) i
  rcases lt_trichotomy (f a (d n) i) (f b (d n) i) with hlt|heq|hgt
  · obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hlt
    exact (h₂.not_ge ((h q).mp h₁).le).elim
  · exact heq
  · obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hgt
    exact (h₂.not_ge ((h q).mpr h₁).le).elim

theorem subgroup_card {S : Subgroup D} (hs : S ≤ compactGroup) :
    #↥S ≤ #(ℕ → Bool) :=
  continuous_card (fun f : S => (f.val : E → E))
    (fun f => (hs f.property).1.continuous)
    (fun _ _ h => Subtype.ext (Equiv.ext (congrFun h)))

theorem plots_card (k : ℕ) : #(G.P k) ≤ #(ℕ → Bool) := by
  let : Nonempty (FiniteTransport.Δ k) := ⟨G.vert 0⟩
  apply continuous_card (fun p : G.P k => fun x : FiniteTransport.Δ k × E => p.val x.1 x.2)
    (fun p => p.regular.jets.value)
  intro p q h
  have eq : p.val = q.val := funext fun t => Equiv.ext fun x => congrFun h (t,x)
  cases p
  cases q
  cases eq
  rfl

open scoped HTNegative.G in
theorem joint_card (k : ℕ) : #(G.J k) ≤ #(ℕ → Bool) := by
  refine le_trans (mk_le_of_injective (f := @G.forget k) ?_) (plots_card k)
  intro p q h
  apply Subtype.ext
  have eq := congrArg (fun u : G.P k => FiniteTransport.ofFamily u.val) h
  exact (p.property.recover (G.vert 0)).symm.trans (eq.trans (q.property.recover (G.vert 0)))

private theorem finsupp_card {A : Type} (R : Type) [Zero R] [Infinite R] [Countable R]
    (ha : #A ≤ #(ℕ → Bool)) : #(A →₀ R) ≤ #(ℕ → Bool) := by
  cases isEmpty_or_nonempty A with
  | inl h => exact mk_le_aleph0.trans countable_bound
  | inr h =>
    rw [mk_finsupp_of_infinite']
    exact max_le ha (mk_le_aleph0.trans countable_bound)


section
variable (R : Type) [CommRing R] [Infinite R] [Countable R]

open groupHomology in
theorem group_homology_card {S : Subgroup D} (hs : S ≤ compactGroup) :
    #↥(groupHomology (Rep.trivial R ↥S R) 2) ≤ #(ℕ → Bool) := by
  have hc : #(↥S × ↥S) ≤ #(ℕ → Bool) := by
    rw [mk_prod, lift_id]
    exact (mul_le_mul' (subgroup_card hs) (subgroup_card hs)).trans_eq
      (mul_eq_self countable_bound)
  let A := Rep.trivial R ↥S R
  have hp : Function.Surjective (H2π A).hom :=
    fun z => H2_induction_on (A := A)
      (C := fun x => ∃ y, (H2π A).hom y = x) z fun y => ⟨y,rfl⟩
  have hm : #(cycles₂ A) ≤ #(↥S × ↥S →₀ R) :=
    mk_le_of_injective (f := fun z : cycles₂ A => z.val) Subtype.val_injective
  exact (mk_le_of_surjective hp).trans (hm.trans (finsupp_card R hc))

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

end HTNegative.M
