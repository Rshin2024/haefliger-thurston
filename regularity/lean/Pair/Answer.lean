import Pair.GResult
import Gap.Main
import FirstOrder.Classification

/-!
# The exact finite connectivity formula in the original fiber

The displayed formula uses natural division. The degree k is written
as a separate argument in the group rank and subgroup statements so
that the abelian-group instance is explicit.
-/
noncomputable section
namespace ExactFinite
open Cardinal Critical.Component CategoryTheory.Limits
open scoped Topology TensorProduct

theorem first (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) :
    (∀ i : ℕ, i < (n + max 2 ((n-1)/(r-1)+1)) →
      Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)) ∧
    Nontrivial (π_ (n + max 2 ((n-1)/(r-1)+1)) (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x) ∧
    #(π_ (n + max 2 ((n-1)/(r-1)+1)) (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x) = 2 ^ ℵ₀ :=
  HTPair.first n r hr hn x

theorem integral_rank (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n)
    (k : ℕ) (hk : k = n + max 2 ((n-1)/(r-1)+1)) [Nontrivial (Fin k)] :
    Module.rank ℤ (Additive
      (π_ k (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)) = 2 ^ ℵ₀ := by
  subst k
  exact HTPair.integral_rank n r hr hn x

theorem rational_rank (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n)
    (k : ℕ) (hk : k = n + max 2 ((n-1)/(r-1)+1)) [Nontrivial (Fin k)] :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive
      (π_ k (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)) = 2 ^ ℵ₀ := by
  subst k
  exact HTPair.rational_rank n r hr hn x

theorem free_subgroup (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n)
    (k : ℕ) (hk : k = n + max 2 ((n-1)/(r-1)+1)) [Nontrivial (Fin k)] :
    ∃ L : ((ℕ → Bool) →₀ ℤ) →ₗ[ℤ] Additive
      (π_ k (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x),
      Function.Injective L := by
  subst k
  exact HTPair.free_subgroup n r hr hn x

theorem homology (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    Module.rank ℤ ↥((TopCat.toSSet.obj (TopCat.of (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n))).homology
      (ModuleCat.of ℤ ℤ) (n + max 2 ((n-1)/(r-1)+1))) = 2 ^ ℵ₀ :=
  HTPair.homology n r hr hn

theorem through_iff (n r N : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) :
    (∀ i : ℕ, i ≤ N → Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)) ↔
      N < (n + max 2 ((n-1)/(r-1)+1)) :=
  HTPair.through_iff n r N hr hn x

theorem add_two (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) :
    Nontrivial (π_ (n+2) (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x) ↔ n ≤ 2*(r-1) :=
  HTPair.add_two n r hr hn x

theorem spheres (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    ∃ F : (ℕ → Bool) →
      C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n + max 2 ((n-1)/(r-1)+1)) + 1))) 1),
        @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
    (∀ b c, b ≠ c → ¬(F b).Homotopic (F c)) ∧
    ∀ b, ¬ ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin ((n + max 2 ((n-1)/(r-1)+1)) + 1))) 1),
      @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
      ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n + max 2 ((n-1)/(r-1)+1)) + 1))) 1),
        g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = F b z :=
  HTPair.spheres n r hr hn

theorem extension_iff (n r N : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    (∀ i : ℕ, i ≤ N →
      ∀ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
        @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
      ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
        @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
      ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
        g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = f z) ↔
          N < (n + max 2 ((n-1)/(r-1)+1)) :=
  HTPair.extension_iff n r N hr hn

theorem transport_first (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    Module.rank ℤ ↥((source (FiniteTransport.E n) r).homology
      (ModuleCat.of ℤ ℤ) ((max 2 ((n-1)/(r-1)+1)))) = 2 ^ ℵ₀ ∧
    Module.rank ℤ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℤ ℤ) ((max 2 ((n-1)/(r-1)+1)))) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((source (FiniteTransport.E n) r).homology
      (ModuleCat.of ℚ ℚ) ((max 2 ((n-1)/(r-1)+1)))) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℚ ℚ) ((max 2 ((n-1)/(r-1)+1)))) = 2 ^ ℵ₀ :=
  HTPair.transport_first n r hr hn

theorem transport_below (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (j : ℕ) (hj : 0 < j) (below : j < (max 2 ((n-1)/(r-1)+1))) :
    IsZero ((source (FiniteTransport.E n) r).homology (ModuleCat.of ℤ ℤ) j) ∧
    IsZero ((@FiniteTransport.simplicial ⟨r-1⟩ n).homology (ModuleCat.of ℤ ℤ) j) :=
  HTPair.transport_below n r hr hn j hj below

theorem homology_below (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (i : ℕ) (hi : 0 < i) (hl : i < (n + max 2 ((n-1)/(r-1)+1))) :
    IsZero ((TopCat.toSSet.obj (TopCat.of (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n))).homology
      (ModuleCat.of ℤ ℤ) i) :=
  HTPair.homology_below n r hr hn i hi hl

theorem at_conjectured_endpoint (n r : ℕ) (hr : 2 ≤ r) (hn : 2 ≤ n) :
    n + max 2 ((n-1)/(r-1)+1) = 2*n ↔ n = 2 ∨ r = 2 :=
  HTPair.firstDegree_eq_twice n r hr hn

theorem at_point (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) :
    (∀ i : ℕ, i ≤ 2*n →
      Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)) ↔ n = 1 ∨ r = 1 := by
  constructor
  · intro h
    by_contra! he
    exact HTPair.fails n r (by omega) (by omega) x h
  · rintro (rfl|rfl) i hi
    · exact FinitePerfect.line r hr x i hi
    · exact FiniteOrders.first_order n hn x i

theorem criterion (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    (∀ x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n, ∀ i : ℕ, i ≤ 2*n →
      Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)) ↔ n = 1 ∨ r = 1 := by
  let x := @PlainFiniteHaefliger.basepoint ⟨r-1⟩ n
  exact ⟨fun h => (at_point n r hn hr x).mp (h x),fun h y => (at_point n r hn hr y).mpr h⟩

theorem sphere_test (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    (∀ i : ℕ, i ≤ 2*n →
      ∀ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),@PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
        ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (i+1))) 1),@PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
          ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
            g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z) ↔ n = 1 ∨ r = 1 := by
  constructor
  · intro h
    by_contra! he
    have bad := (extension_iff n r (2*n) (by omega) (by omega)).mp h
    exact (not_lt_of_ge (HTPair.firstDegree_le n r (by omega) (by omega))) bad
  · rintro (rfl|rfl) i hi f
    · exact FinitePerfect.extension 1 r hn hr i hi f
    · exact FiniteOrders.first_extension n hn i f

private theorem line_degree (r : ℕ) : 1 + max 2 ((1-1)/(r-1)+1) = 3 := by
  simp

/-- On the line the first failure is one degree beyond the 2n test. -/
theorem line (r : ℕ) (hr : 2 ≤ r) (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ 1) :
    (∀ i : ℕ, i ≤ 2 → Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ 1) x)) ∧
    Nontrivial (π_ 3 (@PlainFiniteHaefliger.Framed ⟨r-1⟩ 1) x) ∧
    #(π_ 3 (@PlainFiniteHaefliger.Framed ⟨r-1⟩ 1) x) = 2 ^ ℵ₀ ∧
    Module.rank ℤ (Additive (π_ 3 (@PlainFiniteHaefliger.Framed ⟨r-1⟩ 1) x)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ 3 (@PlainFiniteHaefliger.Framed ⟨r-1⟩ 1) x)) = 2 ^ ℵ₀ := by
  have h := first 1 r hr le_rfl x
  rw [line_degree] at h
  exact ⟨fun i hi => h.1 i (by omega), h.2.1, h.2.2,
    integral_rank 1 r hr le_rfl x 3 (line_degree r).symm,
    rational_rank 1 r hr le_rfl x 3 (line_degree r).symm⟩

theorem line_spheres (r : ℕ) (hr : 2 ≤ r) :
    ∃ F : (ℕ → Bool) → C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        @PlainFiniteHaefliger.Framed ⟨r-1⟩ 1),
    (∀ b c, b ≠ c → ¬(F b).Homotopic (F c)) ∧
    ∀ b, ¬ ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      @PlainFiniteHaefliger.Framed ⟨r-1⟩ 1),
      ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = F b z := by
  have h := spheres 1 r hr le_rfl
  rw [line_degree] at h
  exact h

#print axioms line
#print axioms line_spheres
#print axioms first
#print axioms integral_rank
#print axioms rational_rank
#print axioms free_subgroup
#print axioms homology
#print axioms through_iff
#print axioms add_two
#print axioms spheres
#print axioms extension_iff
#print axioms transport_first
#print axioms transport_below
#print axioms homology_below
#print axioms at_conjectured_endpoint
#print axioms at_point
#print axioms criterion
#print axioms sphere_test

end ExactFinite
