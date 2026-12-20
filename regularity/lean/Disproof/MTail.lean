import Disproof.MDefs
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order

noncomputable section
namespace HTNegative.M
open Filter
open scoped Topology

lemma all_le {w : ℕ → ℝ} (hs : Summable w) (hw : ∀ i, 0 < w i) (i : ℕ) :
    w i ≤ ∑' j, w j :=
  hs.le_tsum i fun j _ => (hw j).le

/-- Keep exactly the indices from n onward, with a vanishing tail budget. -/
theorem tail_budget {w : ℕ → ℝ} (hs : Summable w) (hw : ∀ i, 0 < w i) :
    ∃ (v : ℕ → ℕ → ℝ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
      (∀ n, Summable (v n)) ∧ (∀ n, (∑' i, v n i) ≤ ε n) ∧
      (∀ n i, 0 ≤ v n i) ∧ (∀ n i, n ≤ i → v n i = w i) ∧
      ∀ n, (∑' i, v n i) ≤ ∑' i, w i := by
  let s (n : ℕ) : Set ℕ := {i | i ∉ Finset.range n}
  refine ⟨fun n => (s n).indicator w, fun n => ∑' i : s n, w i,
    (tendsto_tsum_compl_atTop_zero w).comp tendsto_finset_range,
    fun n => hs.indicator (s n), fun n => (tsum_subtype (s n) w).symm.le, ?_, ?_, ?_⟩
  · intro n i
    exact Set.indicator_nonneg (fun j _ => (hw j).le) i
  · intro n i h
    exact Set.indicator_of_mem (show i ∈ s n from by simp [s, h]) w
  · intro n
    apply (hs.indicator (s n)).tsum_le_tsum _ hs
    intro i
    by_cases hi : i ∈ s n
    · exact (Set.indicator_of_mem hi w).le
    · rw [Set.indicator_of_notMem hi]
      exact (hw i).le

end HTNegative.M
