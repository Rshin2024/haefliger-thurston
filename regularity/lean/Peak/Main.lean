import Peak.GResult
import Peak.MTheorem
import Peak.GTransportResult

/-! # The exact first nonzero degree above the dimensional threshold

In the public formulas the regularity is r, with natural number
division. The first nonzero degree is n + ⌈n/(r−1)⌉. -/

noncomputable section
namespace SharpRange
open Cardinal
open scoped Topology TensorProduct

theorem cycles : Peak.G.Obstruction := fun _ => Peak.M.independent_family

theorem first (n r : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) :
    (∀ k : ℕ, k < n+((n-1)/(r-1)+1) →
      Subsingleton (π_ k (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)) ∧
    Nontrivial (π_ (n+((n-1)/(r-1)+1)) (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x) ∧
    #(π_ (n+((n-1)/(r-1)+1)) (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x) = 2 ^ ℵ₀ := by
  obtain ⟨h0,h1⟩ := Peak.G.first_nonzero cycles n r hr hn x
  exact ⟨h0,h1, Peak.G.exact_cardinality cycles n r hr hn x⟩

theorem sharp_c2 (n : ℕ) (hn : 2 ≤ n) (x : @PlainFiniteHaefliger.Framed ⟨1⟩ n) :
    (∀ k : ℕ, k < 2*n → Subsingleton (π_ k (@PlainFiniteHaefliger.Framed ⟨1⟩ n) x)) ∧
    Nontrivial (π_ (2*n) (@PlainFiniteHaefliger.Framed ⟨1⟩ n) x) ∧
    #(π_ (2*n) (@PlainFiniteHaefliger.Framed ⟨1⟩ n) x) = 2 ^ ℵ₀ := by
  have h := first n 2 le_rfl hn x
  rwa [show n+((n-1)/(2-1)+1) = 2*n by omega] at h

theorem fails (n r : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) :
    ¬ ∀ k : ℕ, k ≤ 2*n → Subsingleton (π_ k (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x) := by
  intro h
  have hdiv := Nat.div_le_self (n-1) (r-1)
  have := (first n r hr hn x).2.1
  exact not_subsingleton _ (h (n+((n-1)/(r-1)+1)) (by omega))

theorem rational_rank (n r : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n)
    (k : ℕ) (hk : k = n+((n-1)/(r-1)+1)) [Nontrivial (Fin k)] :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ k (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)) = 2 ^ ℵ₀ := by
  subst k
  exact Peak.G.rational_rank cycles n r hr hn x

theorem integral_rank (n r : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n)
    (k : ℕ) (hk : k = n+((n-1)/(r-1)+1)) [Nontrivial (Fin k)] :
    Module.rank ℤ (Additive (π_ k (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)) = 2 ^ ℵ₀ := by
  subst k
  exact Peak.G.integral_rank cycles n r hr hn x

theorem free_subgroup (n r : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n)
    (k : ℕ) (hk : k = n+((n-1)/(r-1)+1)) [Nontrivial (Fin k)] :
    ∃ L : ((ℕ → Bool) →₀ ℤ) →ₗ[ℤ] Additive (π_ k (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x),
      Function.Injective L := by
  subst k
  exact Peak.G.free_subgroup cycles n r hr hn x

theorem homology (n r : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n) :
    Module.rank ℤ ↥((TopCat.toSSet.obj (TopCat.of (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n))).homology
      (ModuleCat.of ℤ ℤ) (n+((n-1)/(r-1)+1))) = 2 ^ ℵ₀ :=
  Peak.G.homology_rank cycles n r hr hn

theorem spheres (n r : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n)
    (k : ℕ) (hk : k = n+((n-1)/(r-1)+1)) :
    ∃ F : (ℕ → Bool) → C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k+1))) 1),
        @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
      (∀ b c, b ≠ c → ¬(F b).Homotopic (F c)) ∧
      ∀ b, ¬ ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k+1))) 1),
        @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
        ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k+1))) 1),
          g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = F b z := by
  subst k
  exact Peak.G.spheres cycles n r hr hn

#print axioms first
#print axioms sharp_c2
#print axioms fails
#print axioms rational_rank
#print axioms integral_rank
#print axioms free_subgroup
#print axioms homology
#print axioms spheres

end SharpRange
