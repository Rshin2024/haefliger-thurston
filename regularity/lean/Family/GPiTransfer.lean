import Family.MPiHomeo
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! Lift independent integral homology classes across a surjective homomorphism
and transfer the resulting homotopy classes across a homeomorphism. -/
noncomputable section
namespace HTFamily.G
open scoped Topology

private lemma lift_independent {A B ι : Type} [AddCommGroup A] [AddCommGroup B]
    [mb : Module ℤ B] (f : A →+ B) (hf : Function.Surjective f)
    (v : ι → B) (hv : LinearIndependent ℤ v) :
    ∃ w : ι → A, LinearIndependent ℤ w := by
  have hm : mb = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  subst mb
  choose w hw using fun i => hf (v i)
  refine ⟨w, LinearIndependent.of_comp f.toIntLinearMap ?_⟩
  rw [show ⇑f.toIntLinearMap ∘ w = v from funext hw]
  exact hv

theorem many_pi {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}
    (e : X ≃ₜ Y) (x : X)
    (h : ∃ v : (ℕ → Bool) → ↥((TopCat.toSSet.obj (TopCat.of Y)).homology
      (ModuleCat.of ℤ ℤ) (k+2)), LinearIndependent ℤ v)
    (sur : ∃ f : Additive (π_ (k+2) Y (e x)) →+
      ↥((TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ ℤ) (k+2)),
      Function.Surjective f) :
    ∃ v : (ℕ → Bool) → Additive (π_ (k+2) X x), LinearIndependent ℤ v := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨f,hf⟩ := sur
  let E := HTFamily.M.pi_homeo k e x
  let F := f.comp E.toAddMonoidHom
  have hF : Function.Surjective F := hf.comp E.surjective
  exact lift_independent F hF v hv

end HTFamily.G
