import Range.QBoundary
import Range.SResult
import Range.QPlace
import Range.AGrid

/-!
# Integral homology and homotopy below the finite-order threshold

For order r ≥ 2 in dimension n > 0, positive compact transport homology
vanishes in degrees p with p (r−1) < n. The framed fiber is therefore
connected through degree n + (n−1)/(r−1), with natural number division.
In particular at r = 2 the vanishing extends through degree 2n−1.
-/

noncomputable section
namespace HTRange
open Critical.Component FiniteTransport CategoryTheory.Limits
open scoped Topology

theorem projection_step : ProjectionStep :=
  @geom_kill

theorem plots_fill (n r p : ℕ) (hr : 2 ≤ r) (hn : p * (r-1) < n) :
    ∀ j : ℕ, j ≤ p → Fill (X n r Set.univ) j :=
  projection_fill projection_step n r p hr hn

theorem continuous_homology (n r p : ℕ) (hr : 2 ≤ r) (hp : 0 < p)
    (hn : p * (r-1) < n) :
    IsZero ((source (E n) r).homology (ModuleCat.of ℤ ℤ) p) :=
  plot_consequence (plots_fill n r p hr hn) p hp le_rfl

theorem joint_homology (n r p : ℕ) (hr : 2 ≤ r) (hp : 0 < p)
    (hn : p * (r-1) < n) :
    IsZero ((@FiniteTransport.simplicial ⟨r-1⟩ n).homology (ModuleCat.of ℤ ℤ) p) :=
  joint_consequence projection_step n r p hr hn p hp le_rfl

theorem through (n r p : ℕ) (hr : 2 ≤ r) (hn : p * (r-1) < n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n)
    (i : ℕ) (hi : i ≤ n+p) :
    Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x) :=
  connectivity_of_geo projection_step n r p hr hn x i hi

theorem connectivity (n r : ℕ) (hr : 2 ≤ r) (hn : 0 < n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n)
    (i : ℕ) (hi : i ≤ n + (n-1)/(r-1)) :
    Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x) :=
  through n r _ hr (strict_div hn) x i hi

theorem order_two (n : ℕ) (hn : 0 < n) (x : @PlainFiniteHaefliger.Framed ⟨1⟩ n)
    (i : ℕ) (hi : i < 2*n) :
    Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨1⟩ n) x) :=
  connectivity n 2 le_rfl hn x i (by simp; omega)

theorem extension (n r : ℕ) (hr : 2 ≤ r) (hn : 0 < n)
    (i : ℕ) (hi : i ≤ n + (n-1)/(r-1))
    (f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
      @PlainFiniteHaefliger.Framed ⟨r-1⟩ n)) :
    ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
      @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
      ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
        g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = f z :=
  extensions_of_geo projection_step n r _ hr (strict_div hn) i hi f

#print axioms projection_step
#print axioms plots_fill
#print axioms continuous_homology
#print axioms joint_homology
#print axioms through
#print axioms connectivity
#print axioms order_two
#print axioms extension
#print axioms simultaneous
#print axioms grid_exists

end HTRange
