import Orbit.GUpgrade
import Peak.GTransportResult

/-!
# A common first obstruction for all basepoints

Take the least positive degree in which integral compact plot homology
is nonzero. Its shift by the dimension is a homotopy obstruction at
every basepoint, with full extension of prescribed spheres below it.
-/
noncomputable section
namespace HTOrbit.G
open Critical.Component CategoryTheory.Limits Cardinal
open scoped Topology

abbrev PlotZero (n r k : ℕ) : Prop :=
  IsZero ((source (FiniteTransport.E n) r).homology (ModuleCat.of ℤ ℤ) k)

def Extends (n r k : ℕ) : Prop :=
  ∀ f : C(Sph.Round k, Fiber n r), ∃ g : C(Sph.ClosedBall k, Fiber n r),
    ∀ z : Sph.Round k, g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = f z

/-- The two independent growth arguments together give exact rank
in the dimension degree of both transport models for every pair n,r ≥ 2. -/
theorem transport_ranks_all_of (h : Obstruction) (n r : ℕ)
    (hr : 2 ≤ r) (hn : 2 ≤ n) :
    Module.rank ℤ ↥((source (FiniteTransport.E n) r).homology (ModuleCat.of ℤ ℤ) n) = 2 ^ ℵ₀ ∧
    Module.rank ℤ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℤ ℤ) n) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((source (FiniteTransport.E n) r).homology (ModuleCat.of ℚ ℚ) n) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℚ ℚ) n) = 2 ^ ℵ₀ := by
  rcases lt_or_ge n (2*(r-1)) with lo|hi
  · exact transport_ranks_of h n r hr hn lo
  · exact Peak.G.transport_ranks n r n hr hi (Nat.le_mul_of_pos_right n (by omega))

theorem plot_n_ne_of (h : Obstruction) (n r : ℕ) (hr : 2 ≤ r) (hn : 2 ≤ n) :
    ¬ PlotZero n r n := by
  intro hv
  let _ := ModuleCat.isZero_iff_subsingleton.mp hv
  have high := (transport_ranks_all_of h n r hr hn).1
  exact (not_lt_of_ge zero_le) (show ℵ₀ < (0 : Cardinal) by
    simpa only [rank_subsingleton'] using (Cardinal.cantor ℵ₀).trans_eq high.symm)

theorem first_plot {n r : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n) (h : ¬ PlotZero n r n) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ∧ ¬ PlotZero n r k ∧
      (∀ j, 0 < j → j < k → PlotZero n r j) := by
  classical
  have ex : ∃ k, 0 < k ∧ ¬ PlotZero n r k := ⟨n,by omega,h⟩
  let k := Nat.find ex
  have spec : 0 < k ∧ ¬ PlotZero n r k := Nat.find_spec ex
  have le : k ≤ n := Nat.find_min' ex ⟨by omega,h⟩
  have ne : k ≠ 1 := fun e => spec.2 (e.symm ▸
    (show PlotZero n r 1 from FinitePerfect.H_one n r (by omega) (by omega)))
  refine ⟨k,by omega,le,spec.2,?_⟩
  exact fun j hj he => of_not_not fun bad => Nat.find_min ex he ⟨hj,bad⟩

/-- The same degree witnesses failure at all points and for round-sphere extension. -/
theorem first_failure_of (h : Obstruction) (n r : ℕ) (hr : 2 ≤ r) (hn : 2 ≤ n) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ∧ ¬ PlotZero n r k ∧
      (∀ j, 0 < j → j < k → PlotZero n r j) ∧
      (∀ x : Fiber n r, ∀ i : ℕ, i < n+k → Subsingleton (π_ i (Fiber n r) x)) ∧
      (∀ x : Fiber n r, Nontrivial (π_ (n+k) (Fiber n r) x)) ∧
      (∀ i : ℕ, i < n+k → Extends n r i) ∧ ¬ Extends n r (n+k) := by
  obtain ⟨k,hk,le,ne,low⟩ := first_plot hr hn (plot_n_ne_of h n r hr hn)
  have hi := HTEndpoint.through_of_homology n r (k-1) (by omega) hr
    (fun j hj he => low j hj (by omega))
  have top (x : Fiber n r) : Nontrivial (π_ (n+k) (Fiber n r) x) :=
    not_subsingleton_iff_nontrivial.mp
      (fun hs => ne ((HTEndpoint.next_iff n r k (by omega) hr (by omega) low x).mp hs))
  refine ⟨k,hk,le,ne,low,fun x i hlt => hi x i (by omega),top,?_,?_⟩
  · exact fun i hlt => HTEndpoint.round_of_through n r (n+(k-1)) (by omega)
      hi i (by omega)
  intro fills
  let _ : FiniteDirect.Regularity := ⟨r-1⟩
  let y := PlainFiniteHaefliger.basepoint n
  obtain ⟨f,hf⟩ := FiniteDirect.nonextension (by omega : 0 < n+k) y (top y)
  exact hf (fills f)

#print axioms transport_ranks_all_of
#print axioms plot_n_ne_of
#print axioms first_failure_of
end HTOrbit.G
