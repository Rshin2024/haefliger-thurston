import FiniteCritical.GridJets
import FiniteCritical.GridPacking

/-! # One fixed smooth radial cutoff profile and its Whitney rescalings -/

noncomputable section
namespace Critical.GridBuild

open Set Metric
open scoped ContDiff

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {I : Type*} {O : Set X} {r : ℕ}

/-- All quantitative cutoff bounds are taken on the same unit profile. -/
structure Profile (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (r : ℕ) where
  φ : X → ℝ
  coeff : ℝ
  bounds : Bounds r 1 coeff φ
  range : ∀ x, φ x ∈ Icc 0 1
  core : ∀ x, ‖x‖ ≤ 3 → φ x = 1
  vanishes : ∀ x, 4 ≤ ‖x‖ → φ x = 0

theorem exists_profile (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (r : ℕ) : Nonempty (Profile X r) := by
  let b : ContDiffBump (0 : X) := ⟨3, 4, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ r b := b.contDiff (n := r)
  have hex (j : Fin (r+1)) : ∃ a : ℝ, ∀ x, ‖iteratedFDeriv ℝ j.val b x‖ ≤ a := by
    have hj : j.val ≤ r := Nat.le_of_lt_succ j.isLt
    exact (b.hasCompactSupport.iteratedFDeriv j.val).exists_bound_of_continuous
      (hb.continuous_iteratedFDeriv (by exact_mod_cast hj))
  choose A hA using hex
  obtain ⟨a,ha⟩ := (Set.finite_range A).bddAbove
  refine ⟨⟨b, max a 0, ⟨hb, le_max_right _ _, ?_⟩,
    fun _ => ⟨b.nonneg,b.le_one⟩, ?_, ?_⟩⟩
  · intro x j hj
    rw [one_pow, div_one]
    let i : Fin (r+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    exact (hA i x).trans ((ha (mem_range_self i)).trans (le_max_left _ _))
  · intro x hx
    apply b.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right]
    exact hx
  · intro x hx
    apply b.zero_of_le_dist
    rw [dist_zero_right]
    exact hx

namespace Profile

variable (P : Profile X r) (C : Covering I O)

/-- Rescaled cutoff on the i-th ball. -/
def bump (i : I) (x : X) : ℝ := P.φ ((C.rad i)⁻¹ • (x - C.center i))

private theorem norm_coord (i : I) (x : X) :
    ‖(C.rad i)⁻¹ • (x - C.center i)‖ = dist x (C.center i) / C.rad i := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (C.positive i).le),
    ← dist_eq_norm, div_eq_inv_mul]

theorem bump_range (i : I) (x : X) : P.bump C i x ∈ Icc 0 1 := P.range _

theorem bump_one {i : I} {x : X} (hx : dist x (C.center i) ≤ 3 * C.rad i) :
    P.bump C i x = 1 := by
  apply P.core
  rw [norm_coord, div_le_iff₀ (C.positive i)]
  exact hx

theorem bump_zero {i : I} {x : X} (hx : x ∉ C.small i) : P.bump C i x = 0 := by
  apply P.vanishes
  rw [norm_coord, le_div_iff₀ (C.positive i)]
  exact le_of_not_ge (fun h => hx (mem_closedBall.mpr h))

theorem bump_support (i : I) : tsupport (P.bump C i) ⊆ C.small i :=
  closure_minimal (Function.support_subset_iff'.mpr fun _ hx => P.bump_zero C hx)
    isClosed_closedBall

/-- A common factor bound for all bumps and complementary bumps in one product. -/
def factor (P : Profile X r) := 1 + P.coeff * 8 ^ r

theorem factor_one_le : 1 ≤ P.factor :=
  le_add_of_nonneg_right (mul_nonneg P.bounds.nonneg (by positivity))

theorem self_bounds (i : I) : Bounds r (C.side i) P.factor (P.bump C i) := by
  have hsa : C.side i ≤ 8 * C.rad i := by
    unfold Covering.side; linarith [C.positive i]
  exact (P.bounds.rescale _ (C.positive i) (C.side_pos i) hsa).raise
    (C.side_pos i) (le_add_of_nonneg_left zero_le_one)

theorem neighbor_bounds (i j : I) (hij : (C.big i ∩ C.big j).Nonempty) :
    Bounds r (C.side i) P.factor (fun x => 1 - P.bump C j x) := by
  have hsa : C.side i ≤ 8 * C.rad j := by
    unfold Covering.side; linarith [(C.adjacent hij).1]
  exact (P.bounds.rescale _ (C.positive j) (C.side_pos i) hsa).one_sub (C.side_pos i)

end Profile
end Critical.GridBuild
