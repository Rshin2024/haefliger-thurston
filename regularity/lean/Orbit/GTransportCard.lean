import Orbit.GBase
import Family.MCard
import Disproof.GStrataCard

/-!
# Cardinal bounds on transport homology

Continuous spatial evaluation determines each normalized plot. The same
bound holds for joint transports, and passes through chains and homology
for every countably infinite coefficient ring.
-/
noncomputable section
namespace HTOrbit.G
open Cardinal CategoryTheory FiniteOrderTools

theorem plots_card (d : Shape) (k : ℕ) : #(P d k) ≤ #(ℕ → Bool) := by
  let observe : P d k → C(FiniteTransport.Δ k × E d, E d) :=
    fun p => ⟨fun x => p.val x.1 x.2, p.regular.jets.value⟩
  refine (mk_le_of_injective (f := observe) ?_).trans (HTNegative.Reverse.t2_card _ _)
  intro p q h
  exact Critical.Component.Plot.ext fun t =>
    Equiv.ext fun x => ContinuousMap.congr_fun h (t,x)

theorem joint_card (d : Shape) (k : ℕ) : #(J d k) ≤ #(ℕ → Bool) := by
  let _ := reg d
  refine (mk_le_of_injective (f := @forget d k) ?_).trans (plots_card d k)
  intro p q h
  apply Subtype.ext
  have eq := congrArg (fun u : P d k => FiniteTransport.ofFamily u.val) h
  exact (p.property.recover (vert 0)).symm.trans (eq.trans (q.property.recover (vert 0)))

private theorem short_card {R : Type} [CommRing R] {A : ModuleCat.{0} R}
    (S : ShortComplex (ModuleCat.{0} R)) (iso : A ≅ S.homology) :
    #↥A ≤ #↥S.X₂ := by
  let L := LinearMap.range S.moduleCatToCycles
  let e : (LinearMap.ker S.g.hom ⧸ L) ≃ₗ[R] A :=
    (iso ≪≫ S.moduleCatHomologyIso).toLinearEquiv.symm
  have h : Function.Surjective (e ∘ L.mkQ) := e.surjective.comp L.mkQ_surjective
  exact (mk_le_of_surjective h).trans
    (mk_le_of_injective (f := fun z : LinearMap.ker S.g.hom => z.val) Subtype.val_injective)

theorem simplicial_homology_card (R : Type) [CommRing R] [Infinite R] [Countable R]
    (X : Strip.Obj) (k : ℕ) (h : #(X.simplex (k+1)) ≤ #(ℕ → Bool)) :
    #↥(X.simplicial.homology (ModuleCat.of R R) (k+1)) ≤ #(ℕ → Bool) := by
  let C := X.simplicial.chainComplex (ModuleCat.of R R)
  let e : ModuleCat.of R (X.simplex (k+1) →₀ R) ≅ C.X (k+1) :=
    (ModuleCat.finsuppCoconeIsColimit R R (X.simplex (k+1))).coconePointUniqueUpToIso
      (X.simplicial.isColimitChainComplexXCofan (ModuleCat.of R R) (k+1))
  refine (short_card (C.sc' (k+2) (k+1) k)
    (C.homologyIsoSc' (k+2) (k+1) k (ComplexShape.prev_eq' _ rfl)
      (ComplexShape.next_eq' _ rfl))).trans ?_
  exact (mk_le_of_surjective e.toLinearEquiv.surjective).trans (HTFamily.M.finsupp_card R h)

end HTOrbit.G
