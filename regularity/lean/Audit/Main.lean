import Audit.EtaleBasis
import Audit.Lowering
import Audit.Paths
import Audit.RealizationWeights
import Audit.StringsFunctor
import Audit.Transport
import Audit.Zero

/-! For the exact statement in Uniform.Question, the connectivity test
equals the test on the derivative path fiber of the ordinary string nerves.
The comparison covers the optional zero-codimension case. -/
noncomputable section
namespace RegularityProfile.Audit
open scoped Topology

theorem through_all_points [Regularity] (n : ℕ) :
    (∀ x : Framed n, ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Framed n) x)) ↔
    (∀ y : StringFiber n, ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (StringFiber n) y)) := by
  constructor
  · intro h y
    obtain ⟨x,rfl⟩ := (stringFiberHomeo n).surjective y
    exact (through_strings n x).mp (h x)
  · exact fun h x => (through_strings n x).mpr (h _)

theorem connectivity_comparison (r : ℕ∞) (hr : 1 ≤ r) :
    ConnectedInRange r hr ↔
      ∀ n : ℕ, ∀ y : @StringFiber ⟨r,hr⟩ n, ∀ i : ℕ, i ≤ 2*n →
        Subsingleton (π_ i (@StringFiber ⟨r,hr⟩ n) y) := by
  constructor
  · intro h n
    apply (@through_all_points ⟨r,hr⟩ n).mp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact @through_zero ⟨r,hr⟩
    · exact h n hn
  · exact fun h n _ => (@through_all_points ⟨r,hr⟩ n).mpr (h n)

theorem extension_comparison (r : ℕ∞) (hr : 1 ≤ r) :
    SphereProperty r hr ↔
      ∀ n : ℕ, 0 < n → ∀ i : ℕ, i ≤ 2*n →
        ∀ f : C(Sphere i, @StringFiber ⟨r,hr⟩ n), Bounds f := by
  constructor
  · exact fun h n hn i hi => (@sphere_strings ⟨r,hr⟩ n i).mp (h n hn i hi)
  · exact fun h n hn i hi => (@sphere_strings ⟨r,hr⟩ n i).mpr (h n hn i hi)

#print axioms degree_lt_analytic
#print axioms smooth_chart_iff_all_finite
#print axioms germ_eq
#print axioms sheet_basis
#print axioms source_localHomeomorph
#print axioms target_localHomeomorph
#print axioms local_chart_iff_section
#print axioms continuous_compG_on_pairs
#print axioms germArrowsHomeo
#print axioms stringFace_arrow
#print axioms linearEntriesHomeo
#print axioms linearStringFace_arrow
#print axioms normalDerivativeGL_continuous
#print axioms fat_universal
#print axioms normal_germUnitEdge_ne
#print axioms stringFiberHomeo
#print axioms framedEquiv
#print axioms forget_nerve_openEmbedding
#print axioms forget_strings
#print axioms pi_zero_iff
#print axioms framed_zero_contractible
#print axioms connectivity_comparison
#print axioms extension_comparison

end RegularityProfile.Audit
