import Pair.GCriterion
import Pair.GHBelow
import Pair.GProfile
import Pair.GTransport
import Pair.GDiscrete
import Pair.MTheorem

/-!
# First nonzero degree of the framed derivative fiber in every finite order at least two

For n ≥ 1 and r ≥ 2 the first nonzero homotopy group occurs in degree
n + max(2,ceil(n/(r−1))). Its cardinality, integral rank and rational
rank are continuum. The extension criterion quantifies over all spheres
up to the test degree, including prescribed endpoints in degree zero.
-/
noncomputable section
namespace HTPair
open Cardinal
open scoped Topology TensorProduct

theorem all_shapes : G.Obstruction := @M.independent_family

theorem first (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) :
    (∀ i : ℕ, i < firstDegree n r →
      Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)) ∧
    Nontrivial (π_ (firstDegree n r) (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x) ∧
    #(π_ (firstDegree n r) (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x) = 2 ^ ℵ₀ :=
  (G.combined all_shapes n r hr hn).first x

theorem integral_rank (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) :
    Module.rank ℤ (Additive
      (π_ (firstDegree n r) (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)) = 2 ^ ℵ₀ :=
  (G.combined all_shapes n r hr hn).integral x

theorem rational_rank (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive
      (π_ (firstDegree n r) (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)) = 2 ^ ℵ₀ :=
  (G.combined all_shapes n r hr hn).rational x

theorem free_subgroup (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) :
    ∃ L : ((ℕ → Bool) →₀ ℤ) →ₗ[ℤ] Additive
      (π_ (firstDegree n r) (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x),
      Function.Injective L :=
  (G.combined all_shapes n r hr hn).free x

theorem homology (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    Module.rank ℤ ↥((TopCat.toSSet.obj (TopCat.of (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n))).homology
      (ModuleCat.of ℤ ℤ) (firstDegree n r)) = 2 ^ ℵ₀ :=
  (G.combined all_shapes n r hr hn).homology

theorem through_iff (n r N : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) :
    (∀ i : ℕ, i ≤ N → Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)) ↔
      N < firstDegree n r :=
  (G.combined all_shapes n r hr hn).through x N

theorem fails (n r : ℕ) (hr : 2 ≤ r) (hn : 2 ≤ n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) :
    ¬ ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x) :=
  (through_iff n r (2*n) hr (by omega) x).not.mpr (not_lt.mpr (firstDegree_le n r hr hn))

/-- An exact test for the first degree after universal (n+1)-connectivity. -/
theorem add_two (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) :
    Nontrivial (π_ (n+2) (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x) ↔ n ≤ 2*(r-1) :=
  G.add_two_of all_shapes n r hr hn x

theorem spheres (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    ∃ F : (ℕ → Bool) →
      C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (firstDegree n r + 1))) 1),
        @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
    (∀ b c, b ≠ c → ¬(F b).Homotopic (F c)) ∧
    ∀ b, ¬ ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (firstDegree n r + 1))) 1),
      @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
      ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (firstDegree n r + 1))) 1),
        g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = F b z :=
  (G.combined all_shapes n r hr hn).spheres

theorem extension_iff (n r N : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    (∀ i : ℕ, i ≤ N →
      ∀ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
        @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
      ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
        @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
      ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
        g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = f z) ↔
          N < firstDegree n r :=
  (G.combined all_shapes n r hr hn).extension (by omega) N

open Equiv Critical.Component G CategoryTheory.Limits

theorem transport_ranks (n r : ℕ)
    (hr : 2 ≤ r) (hn : 1 ≤ n) (lo : n < 2*(r-1)) :
    Module.rank ℤ ↥((source (FiniteTransport.E n) r).homology (ModuleCat.of ℤ ℤ) 2) = 2 ^ ℵ₀ ∧
    Module.rank ℤ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℤ ℤ) 2) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((source (FiniteTransport.E n) r).homology (ModuleCat.of ℚ ℚ) 2) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℚ ℚ) 2) = 2 ^ ℵ₀ :=
  G.transport_ranks_of all_shapes n r hr hn lo

theorem transport_first (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    Module.rank ℤ ↥((source (FiniteTransport.E n) r).homology
      (ModuleCat.of ℤ ℤ) (firstPlotDegree n r)) = 2 ^ ℵ₀ ∧
    Module.rank ℤ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℤ ℤ) (firstPlotDegree n r)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((source (FiniteTransport.E n) r).homology
      (ModuleCat.of ℚ ℚ) (firstPlotDegree n r)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℚ ℚ) (firstPlotDegree n r)) = 2 ^ ℵ₀ :=
  G.transport_first_of all_shapes n r hr hn

theorem subgroup_ranks (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (S : Subgroup (Perm (FiniteTransport.E n)))
    (h₀ : component (FiniteTransport.E n) r ≤ S) (hs : S ≤ Diff n r) :
    Module.rank ℤ ↥(groupHomology (Rep.trivial ℤ ↥S ℤ) (firstPlotDegree n r)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥(groupHomology (Rep.trivial ℚ ↥S ℚ) (firstPlotDegree n r)) = 2 ^ ℵ₀ :=
  G.subgroup_ranks_of all_shapes n r hr hn S h₀ hs

theorem compact_ranks (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    Module.rank ℤ ↥(groupHomology (Rep.trivial ℤ ↥(Diff n r) ℤ)
      (firstPlotDegree n r)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥(groupHomology (Rep.trivial ℚ ↥(Diff n r) ℚ)
      (firstPlotDegree n r)) = 2 ^ ℵ₀ :=
  G.compact_ranks_of all_shapes n r hr hn

theorem component_ranks (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    Module.rank ℤ ↥(groupHomology
      (Rep.trivial ℤ ↥(component (FiniteTransport.E n) r) ℤ) (firstPlotDegree n r)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥(groupHomology
      (Rep.trivial ℚ ↥(component (FiniteTransport.E n) r) ℚ) (firstPlotDegree n r)) = 2 ^ ℵ₀ :=
  G.component_ranks_of all_shapes n r hr hn

theorem transport_below (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (j : ℕ) (hj : 0 < j) (below : j < firstPlotDegree n r) :
    IsZero ((source (FiniteTransport.E n) r).homology (ModuleCat.of ℤ ℤ) j) ∧
    IsZero ((@FiniteTransport.simplicial ⟨r-1⟩ n).homology (ModuleCat.of ℤ ℤ) j) :=
  G.transport_below n r hr hn j hj below

theorem homology_below (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (i : ℕ) (hi : 0 < i) (hl : i < firstDegree n r) :
    IsZero ((TopCat.toSSet.obj (TopCat.of (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n))).homology
      (ModuleCat.of ℤ ℤ) i) :=
  G.homology_below_of all_shapes n r hr hn i hi hl

#print axioms homology_below
#print axioms all_shapes
#print axioms first
#print axioms add_two
#print axioms integral_rank
#print axioms rational_rank
#print axioms free_subgroup
#print axioms homology
#print axioms through_iff
#print axioms fails
#print axioms spheres
#print axioms extension_iff
#print axioms transport_ranks
#print axioms transport_first
#print axioms subgroup_ranks
#print axioms compact_ranks
#print axioms component_ranks
#print axioms transport_below
end HTPair
