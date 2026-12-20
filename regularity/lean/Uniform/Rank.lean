import Uniform.Sphere
import Family.MPiHomeo
import Mathlib.LinearAlgebra.Dimension.Localization

/-! # Transfer of first failure and of multiple freely distinct spheres -/
noncomputable section
namespace RegularityProfile
open Cardinal
open scoped Topology TensorProduct nonZeroDivisors

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem transfer_rank (m : ℕ) (e : X ≃ₜ Y) (x : X) :
    Module.rank ℤ (Additive (π_ (m+2) X x)) =
      Module.rank ℤ (Additive (π_ (m+2) Y (e x))) :=
  (HTFamily.M.pi_homeo m e x).toIntLinearEquiv.rank_eq

theorem rationalize (m : ℕ) (x : X) :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ (m+2) X x)) =
      Module.rank ℤ (Additive (π_ (m+2) X x)) := by
  let A := Additive (π_ (m+2) X x)
  have step := IsLocalizedModule.rank_eq ℤ⁰ le_rfl (TensorProduct.mk ℤ ℚ A 1)
  have bridge := IsLocalization.rank_eq ℚ ℤ⁰ (N := ℚ ⊗[ℤ] A) le_rfl
  refine bridge.trans ?_
  convert step using 2
  exact Subsingleton.elim _ _

theorem transfer_family {k : ℕ} (e : X ≃ₜ Y)
    (F : (ℕ → Bool) → C(Sphere k,Y))
    (neq : ∀ b c, b ≠ c → ¬(F b).Homotopic (F c))
    (big : ∀ b, ¬Bounds (F b)) :
    ∃ f : (ℕ → Bool) → C(Sphere k,X),
      (∀ b c, b ≠ c → ¬(f b).Homotopic (f c)) ∧ ∀ b, ¬Bounds (f b) := by
  let u : C(X,Y) := ⟨e,e.continuous⟩
  let v : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
  let f := fun b => v.comp (F b)
  have lift (b) : u.comp (f b) = F b :=
    ContinuousMap.ext fun _ => e.apply_symm_apply _
  refine ⟨f,?_,?_⟩
  · intro b c h hbc
    apply neq b c h
    have a := (ContinuousMap.Homotopic.refl u).comp hbc
    rwa [lift b,lift c] at a
  · intro b h
    apply big b
    rw [←lift b]
    exact Bounds.post h u

#print axioms transfer_rank
#print axioms transfer_family
end RegularityProfile
