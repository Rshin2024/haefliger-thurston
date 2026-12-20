import Endpoint.EGeometry
import Endpoint.EReverseWalls
import Endpoint.EReversePlot
import Endpoint.ESphere
import FiniteDirect.RecoveryFinal
import FiniteDirect.Nonextension

/-!
# A comparison of vanishing ranges in both directions

The statements compare integral acyclicity with homotopy vanishing.
Every comparison uses chain fillings on compact supports. The reverse
cut is applied one homology degree at a time.
-/
noncomputable section
namespace HTEndpoint
open FiniteOrderTools FiniteTransport Critical.Component CategoryTheory.Limits
open scoped Topology

/-- Joint transport vanishing is equivalent to vanishing in the shifted
range of the actual derivative fiber, at any one chosen point. -/
theorem through_iff_joint [FiniteDirect.Regularity] (n p : ℕ) (hn : 0 < n)
    (x : PlainFiniteHaefliger.Framed n) :
    (∀ i : ℕ, i ≤ n+p → Subsingleton (π_ i (PlainFiniteHaefliger.Framed n) x)) ↔
    Strip.Acyclic (Box.transports n) p :=
  ⟨fun h => joint_of_free n p (FiniteDirect.Recovery.acyclic_of_connectivity n (n+p) hn x h),
    fun h => HTRange.framed_of_joint n p hn h x⟩

/-- Continuous spatial-jet plot homology and joint transport acyclicity
have the same vanishing ranges in all finite orders at least two. -/
theorem joint_iff_plots [FiniteDirect.Regularity] (n p : ℕ)
    (hr : 2 ≤ FiniteDirect.order) :
    Strip.Acyclic (Box.transports n) p ↔
      ∀ k : ℕ, 0 < k → k ≤ p →
        IsZero ((source (E n) FiniteDirect.order).homology (ModuleCat.of ℤ ℤ) k) :=
  ⟨homology_of_joint n p hr,
    fun h => HTRange.joint_of_fill hr (fill_of_homology n _ p h)⟩

theorem through_iff_plots (n r p : ℕ) (hn : 0 < n) (hr : 2 ≤ r)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) :
    (∀ i : ℕ, i ≤ n+p →
      Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)) ↔
    (∀ k : ℕ, 0 < k → k ≤ p →
      IsZero ((source (E n) r).homology (ModuleCat.of ℤ ℤ) k)) := by
  let _ : FiniteDirect.Regularity := ⟨r-1⟩
  have h : FiniteDirect.order = r :=
    PlainFiniteHaefliger.represented_order r (by omega)
  have e := joint_iff_plots n p (by rwa [h])
  rw [h] at e
  exact (through_iff_joint n p hn x).trans e

/-- The equivalent formulation by extensions of all prescribed sphere maps. -/
theorem round_iff_plots (n r p : ℕ) (hn : 0 < n) (hr : 2 ≤ r) :
    (∀ i : ℕ, i ≤ n+p →
      ∀ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
        @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
      ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
        @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
      ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
        g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = f z) ↔
    (∀ k : ℕ, 0 < k → k ≤ p →
      IsZero ((source (E n) r).homology (ModuleCat.of ℤ ℤ) k)) := by
  let _ : FiniteDirect.Regularity := ⟨r-1⟩
  constructor
  · intro h
    let x := PlainFiniteHaefliger.basepoint n
    apply (through_iff_plots n r p hn hr x).mp
    intro i hi
    rcases Nat.eq_zero_or_pos i with h₀|hp
    · subst i
      exact HTRange.framed_zero n hn x _ (Nat.zero_le _)
    rw [← not_nontrivial_iff_subsingleton]
    intro hne
    obtain ⟨f,hf⟩ := FiniteDirect.nonextension hp x hne
    exact hf (h i hi f)
  · intro h
    exact round_of_through n r (n+p) hn (through_of_homology n r p hn hr h)

end HTEndpoint
