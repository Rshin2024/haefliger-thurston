import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import PathCover

/-!
# Degree two of the discrete group with actual integral coefficients

This uses mathlib's inhomogeneous chain complex, whose generators
include the degenerate simplices. Subtracting the value of the constant
simplex normalizes the universal cocycle.
-/
noncomputable section
namespace HaefligerThurston.Local.Integral
open Finsupp groupHomology HaefligerThurston.Summation
variable {G : Type} [Group G]

abbrev trivialRep (G : Type) [Group G] := Rep.trivial ℤ G ℤ
abbrev boundaries (G : Type) [Group G] : Submodule ℤ (G × G →₀ ℤ) :=
  boundaries₂ (trivialRep G)
abbrev Coeff (G : Type) [Group G] := (G × G →₀ ℤ) ⧸ boundaries G
def q (G : Type) [Group G] : (G × G →₀ ℤ) →ₗ[ℤ] Coeff G := (boundaries G).mkQ

def gen (x y : G) := q G (single (x,y) 1)

lemma tetra (x y z : G) : gen x y + gen (x*y) z = gen y z + gen x (y*z) := by
  have hz : d₃₂ (trivialRep G) (single (x,y,z) (1:ℤ)) ∈ boundaries G := ⟨_,rfl⟩
  have h := (Submodule.Quotient.mk_eq_zero (boundaries G)).mpr hz
  change q G (d₃₂ (trivialRep G) (single (x,y,z) (1:ℤ))) = 0 at h
  rw [d₃₂_single,Rep.trivial_ρ_apply] at h
  change q G (single (y,z) 1 - single (x*y,z) 1 + single (x,y*z) 1 - single (x,y) 1) = 0 at h
  rw [map_sub,map_add,map_sub,sub_eq_zero] at h
  unfold gen
  rw [←h]
  abel

def universal (G : Type) [Group G] : Cocycle G (Coeff G) where
  c x y := gen x y - gen (1:G) 1
  left x := by
    have h := tetra 1 1 x
    rw [one_mul,one_mul,add_comm (gen 1 1)] at h
    exact sub_eq_zero.mpr (add_left_cancel h).symm
  right x := by
    have h := tetra x 1 1
    rw [one_mul,mul_one] at h
    exact sub_eq_zero.mpr (add_right_cancel h)
  law x y z := by
    rw [sub_add_sub_comm,sub_add_sub_comm, tetra]

def affine (f : G → Coeff G) : (G →₀ ℤ) →ₗ[ℤ] Coeff G :=
  linearCombination ℤ (fun g => f g - gen (1:G) 1)

def test (f : G → Coeff G) : (G × G →₀ ℤ) →ₗ[ℤ] Coeff G :=
  q G + (affine f).comp (d₂₁ (trivialRep G)).hom

lemma test_generator (f : G → Coeff G) (x y : G)
    (h : f (x*y) = f x + f y + (universal G).c x y) :
    test f (single (x,y) 1) = 0 := by
  change q G (single (x,y) 1) + affine f (d₂₁ (trivialRep G) (single (x,y) (1:ℤ))) = 0
  rw [d₂₁_single,Rep.trivial_ρ_apply]
  change gen x y + affine f (single y 1 - single (x*y) 1 + single x 1) = 0
  simp only [map_add,map_sub,affine,linearCombination_single,one_smul,h,universal]
  abel

theorem bounds_of_primitive (v : cycles₂ (trivialRep G)) (f : G → Coeff G)
    (h : ∀ a ∈ v.val.support, f (a.1*a.2) = f a.1 + f a.2 + (universal G).c a.1 a.2) :
    v.val ∈ boundaries₂ (trivialRep G) := by
  let z : G × G →₀ ℤ := v.val
  have hz : (d₂₁ (trivialRep G)).hom z = 0 := v.property
  have e : test f z = 0 := by
    have eq : z = ∑ i ∈ z.support, single i (z i) := z.sum_single.symm
    rw [eq,map_sum]
    apply Finset.sum_eq_zero
    rintro ⟨x,y⟩ hxy
    have hs : single (x,y) (z (x,y)) = z (x,y) • single (x,y) (1:ℤ) := by
      rw [smul_single,smul_eq_mul,mul_one]
    rw [hs,map_smul,test_generator f x y (h _ hxy),smul_zero]
  rw [test,LinearMap.add_apply,LinearMap.comp_apply,hz,map_zero,add_zero] at e
  exact (Submodule.Quotient.mk_eq_zero (boundaries G)).mp e

/-- Conditional vanishing theorem for the ordinary homology H₂(G; ℤ).
All assumptions concern a cover by contractible subgroups, bounded
factorizations, and the two-shift data of the base group of tails. -/
theorem vanish {D : Scale G} (cov : D.Covered) (W : D.Splitting) (F : Type) [Group F]
    (traces : ∀ l : Word D.K, val l = 1 → Nonempty (BaseTrace F D.constants l))
    (x : groupHomology (Rep.trivial ℤ G ℤ) 2) : x = 0 := by
  apply H2_induction_on (C:=fun a => a = 0) x
  intro v
  apply (H2π_eq_zero_iff v).mpr
  obtain ⟨f,h⟩ := Scale.covered_primitive cov W F traces (universal G) v.val.support
  exact bounds_of_primitive v f h
end HaefligerThurston.Local.Integral
