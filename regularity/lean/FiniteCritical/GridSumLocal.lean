import FiniteCritical.GridRegular
import FiniteCritical.OverlapBlocks

/-! # Locally finite Whitney sums

The input fields may vary with the cell. Interior derivatives use a fixed
list on a neighborhood, then shrink the list back to the active cells at
the point. No regularity at boundary points is assumed here.
-/

noncomputable section
namespace Critical.GridBuild

open Set Metric Filter Critical.Overlap
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {I : Type*} {O : Set X} {r M : ℕ} {K : ℝ}
    {P : Grid I O r M K} {S : I → X → X} {x : X}

/-- The Whitney sum agrees off the open set with zero. The extension by
the given field is performed separately. -/
def blend (P : Grid I O r M K) (S : I → X → X) (x : X) : X :=
  ∑ q ∈ P.active x, P.ρ q x • S q x

/-- Uniform constant for derivatives through order r. -/
def blendCost (r M : ℕ) (K : ℝ) : ℝ := (M:ℝ) * 2^r * K * 5^r

theorem blendCost_nonneg (r M : ℕ) (hK : 0 ≤ K) : 0 ≤ blendCost r M K := by
  unfold blendCost
  positivity

theorem blend_eq_of_subset (P : Grid I O r M K) (S : I → X → X)
    {x : X} {s : Finset I} (h : P.active x ⊆ s) :
    blend P S x = ∑ q ∈ s, P.ρ q x • S q x := by
  refine Finset.sum_subset h ?_
  intro q _ hn
  have he : P.ρ q x = 0 := by
    by_contra hz
    exact hn ((P.membership x q).mpr (P.support q (subset_tsupport _ hz)))
  rw [he, zero_smul]

/-- Subtract the same comparison function from every term of a partition. -/
theorem blend_sub_at (P : Grid I O r M K) (S : I → X → X)
    (A : X → X) {x : X} (hx : x ∈ O) :
    (blend P S - A) x = blend P (fun q => S q - A) x := by
  simp only [Pi.sub_apply, blend, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, P.unity x hx, one_smul]

namespace Regular

variable [Nontrivial X] (R : Regular P)
include R

/-- Use one finite list on a whole ball about an interior point. -/
theorem blend_local (S : I → X → X) (hx : x ∈ O) :
    ∃ s : Finset I, P.active x ⊆ s ∧
      blend P S =ᶠ[𝓝 x] fun y => ∑ q ∈ s, P.ρ q y • S q y := by
  obtain ⟨s, hs⟩ := R.local_finite x hx
  have hd := half_pos (R.depth_pos x hx)
  refine ⟨s, hs x (mem_ball_self hd), ?_⟩
  filter_upwards [ball_mem_nhds x hd] with y hy
  exact blend_eq_of_subset P S (hs y hy)

theorem blend_at (hS : ∀ q, ContDiff ℝ r (S q)) (hx : x ∈ O) :
    ContDiffAt ℝ r (blend P S) x := by
  obtain ⟨s, -, hs⟩ := R.blend_local S hx
  have hu : ContDiff ℝ r (fun y => ∑ q ∈ s, P.ρ q y • S q y) :=
    ContDiff.sum fun q _ => (P.regular q).smul (hS q)
  exact hu.contDiffAt.congr_of_eventuallyEq hs

theorem blend_smooth (hS : ∀ q, ContDiff ℝ r (S q)) : ContDiffOn ℝ r (blend P S) O :=
  fun _ hx => (R.blend_at hS hx).contDiffWithinAt

/-- Even on a cell boundary the jet involves only the finite active set. -/
theorem blend_jet (hS : ∀ q, ContDiff ℝ r (S q)) (hx : x ∈ O) (j : ℕ) (hj : j ≤ r) :
    iteratedFDeriv ℝ j (blend P S) x =
      ∑ q ∈ P.active x, iteratedFDeriv ℝ j (P.block q (S q)) x := by
  obtain ⟨s, hsub, hs⟩ := R.blend_local S hx
  have hd (q : I) (_ : q ∈ s) : ContDiffAt ℝ j (P.block q (S q)) x :=
    ((P.block_regular q (hS q)).of_le (by exact_mod_cast hj)).contDiffAt
  rw [(hs.iteratedFDeriv ℝ j).eq_of_nhds]
  change iteratedFDeriv ℝ j (fun y => ∑ q ∈ s, P.block q (S q) y) x = _
  rw [iteratedFDeriv_fun_sum_apply (f := fun q => P.block q (S q)) hd]
  exact (Finset.sum_subset hsub fun q _ hn => P.block_zero q (S q) x j hn).symm

theorem blend_sub_jet (hS : ∀ q, ContDiff ℝ r (S q))
    {A : X → X} (hA : ContDiff ℝ r A) (hx : x ∈ O) (j : ℕ) (hj : j ≤ r) :
    iteratedFDeriv ℝ j (blend P S - A) x =
      ∑ q ∈ P.active x, iteratedFDeriv ℝ j (P.block q (S q - A)) x := by
  have he : blend P S - A =ᶠ[𝓝 x] blend P (fun q => S q - A) := by
    filter_upwards [R.open_set.mem_nhds hx] with y hy
    exact blend_sub_at P S A hy
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  exact R.blend_jet (S := fun q => S q - A) (fun q => (hS q).sub hA) hx j hj

end Regular
end Critical.GridBuild
