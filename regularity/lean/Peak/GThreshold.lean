import Peak.GResult
import Peak.GTransportResult

/-! # A sharp criterion for extension through a prescribed degree

The criterion includes the degree-zero extension test. It is formulated
for an entire initial interval of degrees. Its negative direction uses
the first obstructed degree even when the prescribed range is larger.
-/
noncomputable section
namespace Peak.G
open Cardinal
open scoped Topology

/-- Universal finite tests supply the analytic input in all admissible shapes. -/
theorem all_shapes : Obstruction := @M.independent_family

theorem through_iff (n r N : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n) (x : Fiber n r) :
    (∀ i : ℕ, i ≤ N → Subsingleton (π_ i (Fiber n r) x)) ↔ N < Top n r := by
  have e := first_nonzero all_shapes n r hr hn x
  constructor
  · intro h
    by_contra! le
    exact (not_subsingleton_iff_nontrivial.mpr e.2) (h _ le)
  · exact fun h i hi => e.1 i (hi.trans_lt h)

/-- A closed-ball extension exists for every boundary value in all
tested dimensions exactly up to the last vanishing degree. -/
theorem extension_through_iff (n r N : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n) :
    (∀ i : ℕ, i ≤ N → ∀ f : C(Sph.Round i, Fiber n r),
      ∃ g : C(Sph.ClosedBall i, Fiber n r),
        ∀ z : Sph.Round i, g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = f z) ↔
    N < Top n r := by
  constructor
  · intro h
    by_contra! le
    obtain ⟨F,_,hne⟩ := spheres all_shapes n r hr hn
    exact hne (fun _ => false) (h _ le _)
  · intro h i hi f
    unfold Top at h
    exact HTRange.extension n r hr (by omega) i (by omega) f

/-- The first nonzero homotopy group and its singular homology group. -/
theorem sharp_profile (n r : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n) (x : Fiber n r) :
    letI := topIndex hr hn
    (∀ i : ℕ, i < Top n r → Subsingleton (π_ i (Fiber n r) x)) ∧
    Nontrivial (π_ (Top n r) (Fiber n r) x) ∧
    #(π_ (Top n r) (Fiber n r) x) = 2 ^ ℵ₀ ∧
    Module.rank ℤ (Additive (π_ (Top n r) (Fiber n r) x)) = 2 ^ ℵ₀ ∧
    RationalRank (Top n r) x = 2 ^ ℵ₀ ∧
    HasFree (Top n r) x ∧
    Module.rank ℤ (Singular (Fiber n r) (Top n r)) = 2 ^ ℵ₀ := by
  obtain ⟨a,b⟩ := first_nonzero all_shapes n r hr hn x
  exact ⟨a,b,exact_cardinality all_shapes n r hr hn x,
    integral_rank all_shapes n r hr hn x, rational_rank all_shapes n r hr hn x,
    free_subgroup all_shapes n r hr hn x, homology_rank all_shapes n r hr hn⟩

#print axioms through_iff
#print axioms extension_through_iff
#print axioms sharp_profile

end Peak.G
