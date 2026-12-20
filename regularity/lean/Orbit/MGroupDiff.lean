import Orbit.MBar
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-! The alternating integral bar boundary is mathlib's inhomogeneous
differential with trivial integer coefficients, in every degree. -/
noncomputable section
namespace HTOrbit.M

variable {G : Type} [Group G]

theorem face_succ {p : ℕ} (a : Fin (p+1) → G) (j : Fin (p+1)) :
    face j.succ a = Fin.contractNth j (· * ·) a := by
  funext i
  unfold face Fin.contractNth
  rw [Fin.val_succ]
  split_ifs <;> first | rfl | omega

private theorem differential_one (p : ℕ) (a : Fin (p+1) → G) :
    (groupHomology.inhomogeneousChains.d (Rep.trivial ℤ G ℤ) p).hom
      (Finsupp.single a (1 : ℤ)) = bd a := by
  have h₀ : face 0 a = fun i => a i.succ := by
    funext i
    exact ite_eq_left (Nat.zero_le _)
  rw [bd, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, h₀, Fin.val_succ, face_succ]
  exact groupHomology.inhomogeneousChains.d_single (A := Rep.trivial ℤ G ℤ) p a (1 : ℤ)

theorem differential_single (p : ℕ) (a : Fin (p+1) → G) (z : ℤ) :
    (groupHomology.inhomogeneousChains.d (Rep.trivial ℤ G ℤ) p).hom
      (Finsupp.single a z) = z • bd a := by
  have he : Finsupp.single a z = z • Finsupp.single a (1 : ℤ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [he, map_zsmul, differential_one]

theorem differential_sum {p : ℕ} (w : Bar G (p+1)) :
    (groupHomology.inhomogeneousChains.d (Rep.trivial ℤ G ℤ) p).hom w =
      ∑ a ∈ w.support, w a • bd a := by
  have he : w = ∑ a ∈ w.support, Finsupp.single a (w a) := w.sum_single.symm
  conv_lhs => rw [he, map_sum]
  exact Finset.sum_congr rfl fun a _ => differential_single p a (w a)

end HTOrbit.M
