import Disproof.GMany
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! From finite nonboundary tests to an independent family in integral strip homology. -/
noncomputable section
namespace HTNegative.Reverse
open CategoryTheory FiniteOrderTools.Strip

private lemma independent_list {ι V : Type} [AddCommGroup V] (v : ι → V)
    (h : ∀ (l : ℕ) (t : Fin l → ι), Function.Injective t →
      ∀ (a : Fin l → ℤ) (i : Fin l), a i ≠ 0 → (∑ j, a j • v (t j)) ≠ 0) :
    LinearIndependent ℤ v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s a he b hb
  let t : Fin s.card → ι := fun j => (s.equivFin.symm j).val
  have ht : Function.Injective t := Subtype.val_injective.comp s.equivFin.symm.injective
  let i := s.equivFin ⟨b,hb⟩
  have hi : t i = b := congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨b,hb⟩)
  by_contra hne
  apply h s.card t ht (fun j => a (t j)) i (by simpa only [hi] using hne)
  rw [← Finset.sum_attach, Finset.attach_eq_univ, ← s.equivFin.symm.sum_comp] at he
  exact he

private theorem independent_short {ι R : Type} [Ring R]
    {A : ModuleCat.{0} R} (S : ShortComplex (ModuleCat.{0} R))
    (iso : A ≅ S.homology) (z : ι → S.X₂) (hz : ∀ b, S.g (z b) = 0)
    (h : ∀ (l : ℕ) (t : Fin l → ι), Function.Injective t →
      ∀ (a : Fin l → ℤ) (i : Fin l), a i ≠ 0 →
      ∀ w : S.X₁, S.f w ≠ ∑ j, a j • z (t j)) :
    ∃ v : ι → A, LinearIndependent ℤ v := by
  let c : ι → LinearMap.ker S.g.hom := fun b => ⟨z b, hz b⟩
  let L := LinearMap.range S.moduleCatToCycles
  let e : (LinearMap.ker S.g.hom ⧸ L) ≃ₗ[R] A :=
    (iso ≪≫ S.moduleCatHomologyIso).toLinearEquiv.symm
  refine ⟨fun b => e (L.mkQ (c b)), ?_⟩
  apply independent_list
  intro l t ht a i hi he
  have hq : L.mkQ (∑ j, a j • c (t j)) = 0 := by
    apply e.injective
    simpa only [map_sum, map_zsmul, map_zero] using he
  have hr : (∑ j, a j • c (t j)) ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hq
  obtain ⟨w,hw⟩ := hr
  apply h l t ht a i hi w
  have hh := congrArg (LinearMap.ker S.g.hom).subtype hw
  simp only [map_sum, map_zsmul] at hh
  exact hh

/-- Cantor-indexed independent cycles in any positive degree give independent classes. -/
theorem many_homology (X : FiniteOrderTools.Strip.Obj) (m : ℕ) (h : ManyCycles X m) :
    ∃ v : (ℕ → Bool) → ↥(X.simplicial.homology (ModuleCat.of ℤ ℤ) (m+1)),
      LinearIndependent ℤ v := by
  obtain ⟨z,hz,hn⟩ := h
  rw [show (X.simplicial.homology (ModuleCat.of ℤ ℤ) (m+1)).isModule =
      AddCommGroup.toIntModule ↥(X.simplicial.homology (ModuleCat.of ℤ ℤ) (m+1)) from
    Subsingleton.elim _ _]
  apply independent_short (X.complex.sc' (m+2) (m+1) m)
    (X.complex.homologyIsoSc' (m+2) (m+1) m (ComplexShape.prev_eq' _ rfl)
      (ComplexShape.next_eq' _ rfl)) (fun b => X.compare (m+1) (z b))
  · intro b
    change X.complex.d (m+1) m (X.compare (m+1) (z b)) = 0
    rw [X.compare_d (z b), hz, map_zero]
  · intro l t ht a i hi
    change ∀ w : X.complex.X (m+2), X.complex.d (m+2) (m+1) w ≠ ∑ j, a j • X.compare (m+1) (z (t j))
    intro w hw
    obtain ⟨v,rfl⟩ := (X.compare (m+2)).surjective w
    apply hn l t ht a i hi v
    apply (X.compare (m+1)).injective
    simpa only [X.compare_d, map_sum, map_zsmul] using hw

end HTNegative.Reverse
