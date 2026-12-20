import Disproof.AQCast
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-! Coefficient change on the inhomogeneous group homology complex. -/
noncomputable section
namespace HTOrbit.M
open HTNegative.Many (qc qc_single)
open groupHomology.inhomogeneousChains

private theorem trivial_single {G R : Type} [Group G] [CommRing R] {p : ℕ}
    (g : Fin (p+1) → G) (a : R) :
    (d (Rep.trivial R G R) p).hom (Finsupp.single g a) =
      Finsupp.single (fun i : Fin p => g i.succ) a +
        ∑ j : Fin (p+1), (-1 : R)^(j.val+1) •
          Finsupp.single (Fin.contractNth j (· * ·) g) a :=
  d_single (A := Rep.trivial R G R) p g a

/-- The integral boundary maps to the rational boundary in every degree. -/
theorem qc_d {G : Type} [Group G] {p : ℕ} (w : (Fin (p+1) → G) →₀ ℤ) :
    qc ((d (Rep.trivial ℤ G ℤ) p).hom w) =
      (d (Rep.trivial ℚ G ℚ) p).hom (qc w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | single g a =>
    rw [trivial_single g a, qc_single g a, trivial_single g (a : ℚ)]
    simp only [map_add, map_sum, Finsupp.smul_single, smul_eq_mul, qc_single,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

end HTOrbit.M
