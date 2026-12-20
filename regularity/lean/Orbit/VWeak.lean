import Orbit.VHilbert
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Weak limits of the polynomial columns on the selected orbit. -/
noncomputable section
namespace HTOrbit.V
open Filter Metric
open scoped Topology

/-- All scalar tests have a simultaneous ultralimit represented by one unit-ball vector. -/
private theorem weak_unit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (P : ℕ → E) (hunit : ∀ m, ‖P m‖ ≤ 1) (u : Ultrafilter ℕ) :
    ∃ v : E, ‖v‖ ≤ 1 ∧
      ∀ x : E, Tendsto (fun m => inner ℝ x (P m)) u.toFilter (𝓝 (inner ℝ x v)) := by
  have htest (x : E) : ∃ c : ℝ, ‖c‖ ≤ ‖x‖ ∧
      Tendsto (fun m => inner ℝ x (P m)) u.toFilter (𝓝 c) := by
    have hm : closedBall (0 : ℝ) ‖x‖ ∈ u.map (fun m => inner ℝ x (P m)) := by
      rw [Ultrafilter.mem_map]
      change ∀ᶠ m in u.toFilter, inner ℝ x (P m) ∈ closedBall (0 : ℝ) ‖x‖
      refine Eventually.of_forall fun m => mem_closedBall_zero_iff.mpr ?_
      exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hunit m))
    obtain ⟨c, hc, hl⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hm
    exact ⟨c, mem_closedBall_zero_iff.mp hc, hl⟩
  choose f hb hf using htest
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := f
      map_add' := by
        intro x y
        apply tendsto_nhds_unique (hf (x + y))
        exact ((hf x).add (hf y)).congr (fun m => (inner_add_left x y (P m)).symm)
      map_smul' := by
        intro c x
        change f (c • x) = c * f x
        apply tendsto_nhds_unique (hf (c • x))
        exact ((hf x).const_mul c).congr (fun m => (real_inner_smul_left x (P m) c).symm) }
  have hL (x : E) : ‖L x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    exact hb x
  let v := (InnerProductSpace.toDual ℝ E).symm (L.mkContinuous 1 hL)
  refine ⟨v, ?_, ?_⟩
  · exact ((InnerProductSpace.toDual ℝ E).symm.norm_map _).trans_le
      (L.mkContinuous_norm_le zero_le_one hL)
  · intro x
    have e : inner ℝ x v = f x := by
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    rw [e]
    exact hf x

/-- A large diagonal entry and support restriction survive the weak limit. On each
row family the high rows vanish, and the low rows retain all finite square bounds. -/
theorem weak_column {ι J : Type} [Countable ι]
    (P : ℕ → H ι) (o : ι) (ε : ℝ) (S : Set ι)
    (row : J → ι → H ι) (high : J → Set ι)
    (hunit : ∀ m, ‖P m‖ ≤ 1)
    (hdiag : ∀ m, 1 - ε ≤ P m o)
    (hsupp : ∀ m i, i ∉ S → P m i = 0)
    (hkill : ∀ j a, a ∈ high j →
      Tendsto (fun m => inner ℝ (row j a) (P m)) atTop (𝓝 0))
    (hbound : ∀ j, ∃ C : ℝ, ∀ m, ∀ F : Finset ι, (∀ u ∈ F, u ∉ high j) →
      ∑ u ∈ F, (inner ℝ (row j u) (P m)) ^ 2 ≤ C) :
    ∃ v : H ι, ‖v‖ ≤ 1 ∧ 1 - ε ≤ v o ∧ (∀ a, a ∉ S → v a = 0) ∧
      ∀ j, Summable (fun a => (inner ℝ (row j a) v) ^ 2) := by
  classical
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : u.toFilter ≤ atTop := Ultrafilter.of_le _
  obtain ⟨v, hv, hlim⟩ := weak_unit P hunit u
  have hcoord (a : ι) : Tendsto (fun m => P m a) u.toFilter (𝓝 (v a)) := by
    simpa only [δ_inner] using hlim (δ a)
  refine ⟨v, hv, ge_of_tendsto' (hcoord o) hdiag, ?_, ?_⟩
  · intro a ha
    apply tendsto_nhds_unique_of_eventuallyEq (hcoord a) tendsto_const_nhds
    exact Eventually.of_forall fun m => hsupp m a ha
  · intro j
    obtain ⟨C, hC⟩ := hbound j
    have hz (a : ι) (ha : a ∈ high j) : inner ℝ (row j a) v = 0 :=
      tendsto_nhds_unique (hlim _) ((hkill j a ha).mono_left hu)
    refine summable_of_sum_le (c := C) (fun _ => sq_nonneg _) ?_
    intro F
    let L := F.filter fun a => a ∉ high j
    have he : ∑ a ∈ L, (inner ℝ (row j a) v)^2 =
        ∑ a ∈ F, (inner ℝ (row j a) v)^2 := by
      refine Finset.sum_subset (Finset.filter_subset ..) ?_
      intro a ha hn
      have hh : a ∈ high j := by
        by_contra hh
        exact hn (Finset.mem_filter.mpr ⟨ha, hh⟩)
      rw [hz a hh, zero_pow (by decide : 2 ≠ 0)]
    change ∑ a ∈ F, (inner ℝ (row j a) v)^2 ≤ C
    rw [← he]
    apply le_of_tendsto' (tendsto_finsetSum L
      (f := fun a m => (inner ℝ (row j a) (P m))^2) (fun a _ => (hlim _).pow 2))
    exact fun m => hC m L fun _ ha => (Finset.mem_filter.mp ha).2

end HTOrbit.V
