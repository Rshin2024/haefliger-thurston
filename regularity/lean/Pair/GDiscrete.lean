import Pair.GIndex
import Pair.MGroupRank
import Peak.Main

/-! # Discrete group homology at the first transport degree

The two-color and higher-color constructions use the same compact support
and regularity conditions. The rank statement therefore applies to every
intermediate subgroup in both dimension ranges.
-/
noncomputable section
namespace HTPair.G
open Cardinal Equiv Metric Critical.Component Critical.Shift

/-- The compactly supported diffeomorphisms of order r, with no isotopy condition. -/
def Diff (n r : ℕ) : Subgroup (Perm (FiniteTransport.E n)) where
  carrier := {f | ContDiff ℝ r (f : FiniteTransport.E n → FiniteTransport.E n) ∧
    ContDiff ℝ r (f.symm : FiniteTransport.E n → FiniteTransport.E n) ∧
    ∃ R : ℝ, Supported (closedBall (0 : FiniteTransport.E n) R) f}
  one_mem' := ⟨contDiff_id,contDiff_id,1,Supported.one _⟩
  mul_mem' := by
    rintro f g ⟨hf,hf',R,hR⟩ ⟨hg,hg',S,hS⟩
    refine ⟨hf.comp hg,hg'.comp hf',max R S,?_⟩
    exact (hR.mono (closedBall_subset_closedBall (le_max_left _ _))).mul
      (hS.mono (closedBall_subset_closedBall (le_max_right _ _)))
  inv_mem' := by
    rintro f ⟨hf,hf',R,hR⟩
    exact ⟨hf',hf,R,hR.inv⟩

theorem component_le_diff (n r : ℕ) :
    component (FiniteTransport.E n) r ≤ Diff n r := by
  intro f hf
  let g : component (FiniteTransport.E n) r := ⟨f,hf⟩
  exact ⟨(component_regular g).1,(component_regular g).2,component_support g⟩

theorem subgroup_ranks_of (h : Obstruction) (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (S : Subgroup (Perm (FiniteTransport.E n)))
    (h₀ : component (FiniteTransport.E n) r ≤ S) (hs : S ≤ Diff n r) :
    Module.rank ℤ ↥(groupHomology (Rep.trivial ℤ ↥S ℤ) (firstPlotDegree n r)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥(groupHomology (Rep.trivial ℚ ↥S ℚ) (firstPlotDegree n r)) = 2 ^ ℵ₀ := by
  have e : r-1+1 = r := by omega
  have h₀' : component (FiniteTransport.E n) (r-1+1) ≤ S := by rwa [e]
  have hs' : S ≤ Diff n (r-1+1) := by rwa [e]
  rcases lt_or_ge n (2*(r-1)) with lo|hi
  · rw [firstPlotDegree_low n r hr hn lo]
    exact M.ranks_of_family (h (setting n r hr hn lo)) S h₀' hs'
  · rw [firstPlotDegree_high n r hr hi]
    exact Peak.M.subgroup_ranks (d := Peak.G.endpoint n r hr hi) S h₀' hs'

theorem compact_ranks_of (h : Obstruction) (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    Module.rank ℤ ↥(groupHomology (Rep.trivial ℤ ↥(Diff n r) ℤ)
      (firstPlotDegree n r)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥(groupHomology (Rep.trivial ℚ ↥(Diff n r) ℚ)
      (firstPlotDegree n r)) = 2 ^ ℵ₀ :=
  subgroup_ranks_of h n r hr hn _ (component_le_diff n r) le_rfl

theorem component_ranks_of (h : Obstruction) (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    Module.rank ℤ ↥(groupHomology
      (Rep.trivial ℤ ↥(component (FiniteTransport.E n) r) ℤ) (firstPlotDegree n r)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥(groupHomology
      (Rep.trivial ℚ ↥(component (FiniteTransport.E n) r) ℚ) (firstPlotDegree n r)) = 2 ^ ℵ₀ :=
  subgroup_ranks_of h n r hr hn _ le_rfl (component_le_diff n r)

end HTPair.G
