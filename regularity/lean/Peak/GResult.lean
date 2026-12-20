import Peak.GEndpoint
import Peak.GSpheres
import Peak.GBarCycle

/-!
# Sharp integral and rational ranks at the first nonzero homotopy degree

The only analytic input here is a family of arbitrarily small commuting
colors excluding finite bar fillings. The lower transfer is the proved
strict-range theorem. Every conclusion uses the ordinary derivative path
fiber with the fat topology on both nerves.
-/
noncomputable section
namespace Peak.G
open Cardinal
open scoped Topology TensorProduct

/-- Vanishing holds through the preceding degree at every basepoint. -/
theorem below (n r : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n)
    (x : Fiber n r) (k : ℕ) (hk : k < Top n r) :
    Subsingleton (π_ k (Fiber n r) x) := by
  unfold Top at hk
  exact HTRange.connectivity n r hr (by omega) x k (by omega)

theorem exact_cardinality (h : Obstruction) (n r : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n)
    (x : Fiber n r) : #(π_ (Top n r) (Fiber n r) x) = 2 ^ ℵ₀ :=
  cardinal (d := endpoint n r hr hn) (endpoint_low n r hr hn) (joint_many (h (endpoint n r hr hn))) x

theorem integral_rank (h : Obstruction) (n r : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n)
    (x : Fiber n r) :
    letI := topIndex hr hn
    Module.rank ℤ (Additive (π_ (Top n r) (Fiber n r) x)) = 2 ^ ℵ₀ :=
  rank (d := endpoint n r hr hn) (endpoint_low n r hr hn) (joint_many (h (endpoint n r hr hn))) x

/-- Rational rank and a specified free subgroup at a general homotopy degree. -/
def RationalRank {Y : Type} [TopologicalSpace Y] (k : ℕ) [Nontrivial (Fin k)] (x : Y) :=
  Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ k Y x))

def HasFree {Y : Type} [TopologicalSpace Y] (k : ℕ) [Nontrivial (Fin k)] (x : Y) :=
  ∃ L : ((ℕ → Bool) →₀ ℤ) →ₗ[ℤ] Additive (π_ k Y x), Function.Injective L

private theorem shape_Q (d : Shape) (h : M.IndependentFamily d)
    (low : (d.p-1)*d.d < d.n) (x : Space d) :
    RationalRank (d.n+d.p) x = 2 ^ ℵ₀ :=
  rank_Q low h x

private theorem shape_free (d : Shape) (h : M.IndependentFamily d)
    (low : (d.p-1)*d.d < d.n) (x : Space d) :
    HasFree (d.n+d.p) x :=
  free low (joint_many h) x

theorem rational_rank (h : Obstruction) (n r : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n)
    (x : Fiber n r) :
    letI := topIndex hr hn
    RationalRank (Top n r) x = 2 ^ ℵ₀ :=
  shape_Q (endpoint n r hr hn) (h (endpoint n r hr hn)) (endpoint_low n r hr hn) x

theorem free_subgroup (h : Obstruction) (n r : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n)
    (x : Fiber n r) :
    letI := topIndex hr hn
    HasFree (Top n r) x :=
  shape_free (endpoint n r hr hn) (h (endpoint n r hr hn)) (endpoint_low n r hr hn) x

theorem homology_rank (h : Obstruction) (n r : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n) :
    Module.rank ℤ (Singular (Fiber n r) (Top n r)) = 2 ^ ℵ₀ :=
  sing_rank (d := endpoint n r hr hn) (endpoint_low n r hr hn) (joint_many (h (endpoint n r hr hn)))

theorem first_nonzero (h : Obstruction) (n r : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n)
    (x : Fiber n r) :
    (∀ k : ℕ, k < Top n r → Subsingleton (π_ k (Fiber n r) x)) ∧
      Nontrivial (π_ (Top n r) (Fiber n r) x) := by
  refine ⟨below n r hr hn x, ?_⟩
  obtain ⟨L,hL⟩ := free_subgroup h n r hr hn x
  exact (Additive.toMul.injective.comp hL).nontrivial

theorem spheres (h : Obstruction) (n r : ℕ) (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n) :
    ∃ F : (ℕ → Bool) → C(Sph.Round (Top n r), Fiber n r),
      (∀ b c, b ≠ c → ¬(F b).Homotopic (F c)) ∧
      ∀ b, ¬ ∃ g : C(Sph.ClosedBall (Top n r), Fiber n r),
        ∀ z : Sph.Round (Top n r), g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = F b z :=
  many_spheres (d := endpoint n r hr hn) (endpoint_low n r hr hn) (joint_many (h (endpoint n r hr hn)))

#print axioms below
#print axioms first_nonzero
#print axioms integral_rank
#print axioms rational_rank
#print axioms free_subgroup
#print axioms exact_cardinality
#print axioms homology_rank
#print axioms spheres
end Peak.G
