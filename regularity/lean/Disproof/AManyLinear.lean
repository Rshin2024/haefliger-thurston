import Disproof.AManyDefs
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! Finite injective lists detect every integral dependence among the branches. -/
noncomputable section
namespace HTNegative.Many

theorem independent {V : Type} [AddCommGroup V] (v : Branch → V)
    (h : ∀ (l : ℕ) (t : Fin l → Branch), Function.Injective t →
      ∀ (a : Fin l → ℤ) (i : Fin l), a i ≠ 0 → (∑ j, a j • v (t j)) ≠ 0) :
    LinearIndependent ℤ v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s a he b hb
  let t : Fin s.card → Branch := fun j => (s.equivFin.symm j).val
  have ht : Function.Injective t := Subtype.val_injective.comp s.equivFin.symm.injective
  let i := s.equivFin ⟨b,hb⟩
  have hi : t i = b := congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨b,hb⟩)
  by_contra hne
  apply h s.card t ht (fun j => a (t j)) i (by simpa only [hi] using hne)
  rw [← Finset.sum_attach, Finset.attach_eq_univ, ← s.equivFin.symm.sum_comp] at he
  exact he

end HTNegative.Many
