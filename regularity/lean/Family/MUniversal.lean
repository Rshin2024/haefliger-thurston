import FiniteCritical.HurCycleCore
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# A surjection onto integral homology from simplex labels

Suppose differences with identical faces realize every element of A,
and every abelian cocycle factors through the labels, up to a coboundary.
Then the labels extend linearly to cycles. Their kernel consists of
boundaries. The quotient therefore maps onto integral homology.
-/
noncomputable section
namespace HTFamily.M
open CategoryTheory Simplicial
open FiniteOrderTools.Hur.Cycle

variable {A : Type} [AddCommGroup A] {X : SSet.{0}}

private theorem short_surjection (S : ShortComplex (ModuleCat.{0} ℤ))
    (f : S.X₂ →ₗ[ℤ] A)
    (hs : ∀ a, ∃ x : S.X₂, S.g x = 0 ∧ f x = a)
    (hi : ∀ x : S.X₂, S.g x = 0 → f x = 0 → x ∈ LinearMap.range S.f.hom) :
    ∃ ψ : A →+ ↥S.homology, Function.Surjective ψ := by
  let : Module ℤ (LinearMap.ker S.g.hom) := (LinearMap.ker S.g.hom).module
  let g := f.comp (LinearMap.ker S.g.hom).subtype
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨x,hx,ha⟩ := hs a
    exact ⟨⟨x,hx⟩,ha⟩
  let L := LinearMap.range S.moduleCatToCycles
  have hk : LinearMap.ker g ≤ L := by
    intro x hx
    obtain ⟨u,hu⟩ := hi x.val x.property hx
    exact ⟨u,Subtype.ext hu⟩
  let : Module ℤ (LinearMap.ker S.g.hom ⧸ g.ker) := Submodule.Quotient.module g.ker
  let : Module ℤ (LinearMap.ker S.g.hom ⧸ L) := Submodule.Quotient.module L
  let e := (g.quotKerEquivOfSurjective hg).symm.toAddEquiv
  let q := (Submodule.factor hk).toAddMonoidHom
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨x,rfl⟩ := L.mkQ_surjective z
    exact ⟨g.ker.mkQ x,rfl⟩
  let u := S.moduleCatHomologyIso.toLinearEquiv.symm.toAddEquiv
  exact ⟨u.toAddMonoidHom.comp (q.comp e.toAddMonoidHom),
    u.surjective.comp (hq.comp e.surjective)⟩

/-- No cocycle property of the labels is needed for surjectivity. -/
structure Generates (X : SSet.{0}) {k : ℕ} (w : X _⦋k+1⦌ → A) : Prop where
  onto : ∀ a : A, ∃ x y : X _⦋k+1⦌, (∀ i, X.δ i x = X.δ i y) ∧ w x - w y = a
  factor : ∀ {B : Type} [AddCommGroup B] (u : X _⦋k+1⦌ → B),
    (∀ z : X _⦋k+2⦌, ∑ i : Fin (k+3), (-1:ℤ)^i.val • u (X.δ i z) = 0) →
      ∃ (L : A →+ B) (t : X _⦋k⦌ → B), ∀ x : X _⦋k+1⦌,
        u x = L (w x) + ∑ i : Fin (k+2), (-1:ℤ)^i.val • t (X.δ i x)

namespace Generates

private def gen {k : ℕ} (x : X _⦋k⦌) : (X.chainComplex integral).X k :=
  (X.ιChainComplex (R:=integral) x).hom (1:ℤ)

private lemma eval_gen {k : ℕ} (u : X _⦋k⦌ → A) (x : X _⦋k⦌) :
    (evaluate u).hom (gen x) = u x := by
  exact (congrArg (fun f => ModuleCat.Hom.hom f (1:ℤ)) (on_simplex u x)).trans
    (send_value _)

private lemma boundary_gen {k : ℕ} (x : X _⦋k+1⦌) :
    (X.chainComplex integral).d (k+1) k (gen x) =
      ∑ i : Fin (k+2), (-1:ℤ)^i.val • gen (X.δ i x) := by
  have h := congrArg (fun f => ModuleCat.Hom.hom f (1:ℤ)) (X.ιChainComplex_d integral x)
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_sum,
    LinearMap.sum_apply,ModuleCat.hom_smul,LinearMap.smul_apply] at h
  exact h

private lemma chain_ext {k : ℕ} (f g : ((X.chainComplex integral).X k) ⟶ ModuleCat.of ℤ A)
    (h : ∀ x : X _⦋k⦌, f (gen x) = g (gen x)) : f = g := by
  apply SSet.chainComplex_hom_ext
  intro x
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change ℤ at v
  have e : v = v • (1:ℤ) := by simp
  rw [e,map_zsmul,map_zsmul]
  exact congrArg (v • ·) (h x)


private def asHom {U : ModuleCat.{0} ℤ} (f : U →+ A) : U ⟶ ModuleCat.of ℤ A :=
  ModuleCat.ofHom {
    toFun := f
    map_add' := f.map_add
    map_smul' := by
      intro r u
      let : Module ℤ U := U.isModule
      have h := Int.cast_smul_eq_zsmul ℤ r u
      rw [Int.cast_id] at h
      exact (congrArg f h).trans (map_zsmul f r u) }

variable {k : ℕ}

private theorem kernel {w : X _⦋k+1⦌ → A} (hw : Generates X w)
    (z : (X.chainComplex integral).X (k+1)) (hz : (X.chainComplex integral).d (k+1) k z = 0)
    (he : (evaluate w).hom z = 0) :
    z ∈ LinearMap.range ((X.chainComplex integral).d (k+2) (k+1)).hom := by
  let C := X.chainComplex integral
  let L := LinearMap.range (C.d (k+2) (k+1)).hom
  let B := (C.X (k+1)) ⧸ L
  let q : (C.X (k+1)) →+ B := L.mkQ.toAddMonoidHom
  let u : X _⦋k+1⦌ → B := fun x => q (gen x)
  have hu (x : X _⦋k+2⦌) : ∑ i : Fin (k+3), (-1:ℤ)^i.val • u (X.δ i x) = 0 := by
    have h : q (C.d (k+2) (k+1) (gen x)) = 0 :=
      (Submodule.Quotient.mk_eq_zero L).mpr ⟨gen x,rfl⟩
    rw [boundary_gen,map_sum] at h
    simpa only [map_zsmul] using h
  obtain ⟨l,t,ht⟩ := hw.factor u hu
  have eq : asHom (U := C.X (k+1)) q =
      evaluate w ≫ asHom (U := ModuleCat.of ℤ A) l + C.d (k+1) k ≫ evaluate t := by
    apply chain_ext
    intro x
    change q (gen x) = l ((evaluate w).hom (gen x)) + (evaluate t).hom (C.d (k+1) k (gen x))
    rw [eval_gen,boundary_gen,map_sum]
    simp only [map_zsmul,eval_gen t]
    exact ht x
  have e := ConcreteCategory.congr_hom eq z
  change q z = l ((evaluate w).hom z) + (evaluate t).hom (C.d (k+1) k z) at e
  rw [hz,he,map_zero,map_zero,zero_add] at e
  exact (Submodule.Quotient.mk_eq_zero L).mp e


theorem homology_surjection {w : X _⦋k+1⦌ → A} (hw : Generates X w) :
    ∃ ψ : A →+ ↥(X.homology integral (k+1)), Function.Surjective ψ := by
  let C := X.chainComplex integral
  let e := C.homologyIsoSc' (k+2) (k+1) k (ComplexShape.prev_eq' _ rfl)
    (ComplexShape.next_eq' _ rfl)
  have hs (a : A) : ∃ z : C.X (k+1), C.d (k+1) k z = 0 ∧ (evaluate w).hom z = a := by
    obtain ⟨x,y,hxy,he⟩ := hw.onto a
    refine ⟨gen x - gen y,?_,?_⟩
    · rw [map_sub,boundary_gen,boundary_gen]
      simp only [hxy, sub_self]
    · rw [map_sub,eval_gen,eval_gen,he]
  obtain ⟨v,hv⟩ := short_surjection (C.sc' (k+2) (k+1) k) (evaluate w).hom hs hw.kernel
  let a := e.toLinearEquiv.symm.toAddEquiv
  exact ⟨a.toAddMonoidHom.comp v, a.surjective.comp hv⟩

end Generates
end HTFamily.M
