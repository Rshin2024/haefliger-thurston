import Orbit.GFirst
import Orbit.MTheorem

/-!
# Failure in the remaining finite-order range

The determinant cochain obstructs transport homology in degree n.
The reverse comparison detects a nonzero homotopy group somewhere
between n+2 and 2n at every basepoint. In codimension two these two
endpoints coincide. The rank conclusion there uses the universal
one-extra-degree bound established independently of the detector.
-/
noncomputable section
namespace HTOrbit.G
open Cardinal Critical.Component
open scoped Topology TensorProduct

theorem all_shapes : Obstruction := @M.independent_family

theorem transport_ranks (n r : ℕ)
    (hr : 2 ≤ r) (hn : 2 ≤ n) (lo : n < 2*(r-1)) :
    Module.rank ℤ ↥((source (FiniteTransport.E n) r).homology (ModuleCat.of ℤ ℤ) n) = 2 ^ ℵ₀ ∧
    Module.rank ℤ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℤ ℤ) n) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((source (FiniteTransport.E n) r).homology (ModuleCat.of ℚ ℚ) n) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℚ ℚ) n) = 2 ^ ℵ₀ :=
  transport_ranks_of all_shapes n r hr hn lo

theorem fails_through (n r : ℕ)
    (hr : 2 ≤ r) (hn : 2 ≤ n) (lo : n < 2*(r-1)) (x : Fiber n r) :
    ¬ ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Fiber n r) x) :=
  fails_through_of all_shapes n r hr hn lo x

theorem failure_at (n r : ℕ) (hr : 2 ≤ r)
    (hn : 2 ≤ n) (lo : n < 2*(r-1)) (x : Fiber n r) :
    ∃ i : ℕ, n+1 < i ∧ i ≤ 2*n ∧ Nontrivial (π_ i (Fiber n r) x) :=
  failure_at_of all_shapes n r hr hn lo x

theorem sphere_at (n r : ℕ) (hr : 2 ≤ r)
    (hn : 2 ≤ n) (lo : n < 2*(r-1)) :
    ∃ i : ℕ, n+1 < i ∧ i ≤ 2*n ∧
      ∃ f : C(Sph.Round i, Fiber n r), ¬ ∃ g : C(Sph.ClosedBall i, Fiber n r),
        ∀ z : Sph.Round i, g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = f z :=
  sphere_at_of all_shapes n r hr hn lo

theorem dichotomy (d : Shape) (x : Space d) :
    (∃ i : ℕ, d.n+1 < i ∧ i < d.n+d.p ∧ Nontrivial (π_ i (Space d) x)) ∨
    (Low d ∧
      Module.rank ℤ (Additive (π_ (d.n+d.p) (Space d) x)) = 2 ^ ℵ₀ ∧
      Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ (d.n+d.p) (Space d) x)) = 2 ^ ℵ₀) :=
  dichotomy_of all_shapes d x

theorem plane_rank (r : ℕ) (hr : 2 ≤ r)
    (lo : 2 < 2*(r-1)) (x : Fiber 2 r) :
    Module.rank ℤ (Additive (π_ 4 (Fiber 2 r) x)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ 4 (Fiber 2 r) x)) = 2 ^ ℵ₀ :=
  plane_rank_of all_shapes r hr lo x

theorem plane_cardinality (r : ℕ) (hr : 2 ≤ r)
    (lo : 2 < 2*(r-1)) (x : Fiber 2 r) :
    #(π_ 4 (Fiber 2 r) x) = 2 ^ ℵ₀ :=
  plane_cardinality_of all_shapes r hr lo x

theorem plane_free (r : ℕ) (hr : 2 ≤ r)
    (lo : 2 < 2*(r-1)) (x : Fiber 2 r) :
    ∃ L : ((ℕ → Bool) →₀ ℤ) →ₗ[ℤ] Additive (π_ 4 (Fiber 2 r) x), Function.Injective L :=
  plane_free_of all_shapes r hr lo x

theorem plane_homology (r : ℕ) (hr : 2 ≤ r)
    (lo : 2 < 2*(r-1)) : Module.rank ℤ (Singular (Fiber 2 r) 4) = 2 ^ ℵ₀ :=
  plane_homology_of all_shapes r hr lo

theorem plane_spheres (r : ℕ) (hr : 2 ≤ r)
    (lo : 2 < 2*(r-1)) :
    ∃ F : (ℕ → Bool) → C(Sph.Round 4, Fiber 2 r),
      (∀ b c, b ≠ c → ¬(F b).Homotopic (F c)) ∧
      ∀ b, ¬ ∃ g : C(Sph.ClosedBall 4, Fiber 2 r),
        ∀ z : Sph.Round 4, g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = F b z :=
  plane_spheres_of all_shapes r hr lo

theorem plane_all (r : ℕ) (hr : 2 ≤ r) (x : Fiber 2 r) :
    (∀ i : ℕ, i < 4 → Subsingleton (π_ i (Fiber 2 r) x)) ∧
    Nontrivial (π_ 4 (Fiber 2 r) x) ∧ #(π_ 4 (Fiber 2 r) x) = 2 ^ ℵ₀ ∧
    Module.rank ℤ (Additive (π_ 4 (Fiber 2 r) x)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ 4 (Fiber 2 r) x)) = 2 ^ ℵ₀ :=
  plane_all_of all_shapes r hr x

theorem plane_spheres_all (r : ℕ) (hr : 2 ≤ r) :
    ∃ F : (ℕ → Bool) → C(Sph.Round 4, Fiber 2 r),
      (∀ b c, b ≠ c → ¬(F b).Homotopic (F c)) ∧
      ∀ b, ¬ ∃ g : C(Sph.ClosedBall 4, Fiber 2 r),
        ∀ z : Sph.Round 4, g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = F b z :=
  plane_spheres_all_of all_shapes r hr

theorem plot_n_ne (n r : ℕ) (hr : 2 ≤ r) (hn : 2 ≤ n) :
    ¬ PlotZero n r n :=
  plot_n_ne_of all_shapes n r hr hn

theorem first_failure (n r : ℕ) (hr : 2 ≤ r) (hn : 2 ≤ n) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ∧ ¬ PlotZero n r k ∧
      (∀ j, 0 < j → j < k → PlotZero n r j) ∧
      (∀ x : Fiber n r, ∀ i : ℕ, i < n+k → Subsingleton (π_ i (Fiber n r) x)) ∧
      (∀ x : Fiber n r, Nontrivial (π_ (n+k) (Fiber n r) x)) ∧
      (∀ i : ℕ, i < n+k → Extends n r i) ∧ ¬ Extends n r (n+k) :=
  first_failure_of all_shapes n r hr hn

theorem transport_ranks_all (n r : ℕ)
    (hr : 2 ≤ r) (hn : 2 ≤ n) :
    Module.rank ℤ ↥((source (FiniteTransport.E n) r).homology (ModuleCat.of ℤ ℤ) n) = 2 ^ ℵ₀ ∧
    Module.rank ℤ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℤ ℤ) n) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((source (FiniteTransport.E n) r).homology (ModuleCat.of ℚ ℚ) n) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℚ ℚ) n) = 2 ^ ℵ₀ :=
  transport_ranks_all_of all_shapes n r hr hn

#print axioms transport_ranks_all
#print axioms first_failure
#print axioms plot_n_ne
#print axioms transport_ranks
#print axioms fails_through
#print axioms failure_at
#print axioms sphere_at
#print axioms dichotomy
#print axioms plane_rank
#print axioms plane_cardinality
#print axioms plane_free
#print axioms plane_homology
#print axioms plane_spheres
#print axioms plane_all
#print axioms plane_spheres_all

end HTOrbit.G
