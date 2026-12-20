import Orbit.GCore
import Orbit.GRank

/-! # The obstruction in codimension two is exactly in degree four -/
noncomputable section
namespace HTOrbit.G
open Cardinal
open scoped Topology TensorProduct

private def PairRanksPi {Y : Type} [TopologicalSpace Y] (k : ℕ)
    [Nontrivial (Fin k)] (x : Y) : Prop :=
  Module.rank ℤ (Additive (π_ k Y x)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ k Y x)) = 2 ^ ℵ₀

private theorem ranks_at {d : Shape} (low : Low d) (h : M.IndependentFamily d)
    (x : Space d) : PairRanksPi (d.n+d.p) x :=
  ⟨rank low (joint_many h) x, rank_Q low h x⟩

private theorem at_plane (h : Obstruction) (r : ℕ) (hr : 2 ≤ r)
    (lo : 2 < 2*(r-1)) (x : Fiber 2 r) :
    PairRanksPi 4 x :=
  ranks_at (low_plane (setting 2 r hr le_rfl lo) rfl) (h _) x

theorem plane_rank_of (h : Obstruction) (r : ℕ) (hr : 2 ≤ r)
    (lo : 2 < 2*(r-1)) (x : Fiber 2 r) :
    Module.rank ℤ (Additive (π_ 4 (Fiber 2 r) x)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ 4 (Fiber 2 r) x)) = 2 ^ ℵ₀ :=
  at_plane h r hr lo x

theorem plane_cardinality_of (h : Obstruction) (r : ℕ) (hr : 2 ≤ r)
    (lo : 2 < 2*(r-1)) (x : Fiber 2 r) :
    #(π_ 4 (Fiber 2 r) x) = 2 ^ ℵ₀ :=
  cardinal (low_plane (setting 2 r hr le_rfl lo) rfl) (joint_many (h _)) x

private def ContainsFree {Y : Type} [TopologicalSpace Y] (k : ℕ)
    [Nontrivial (Fin k)] (x : Y) : Prop :=
  ∃ L : ((ℕ → Bool) →₀ ℤ) →ₗ[ℤ] Additive (π_ k Y x), Function.Injective L

private theorem free_at {d : Shape} (low : Low d) (h : M.IndependentFamily d)
    (x : Space d) : ContainsFree (d.n+d.p) x :=
  free low (joint_many h) x

theorem plane_free_of (h : Obstruction) (r : ℕ) (hr : 2 ≤ r)
    (lo : 2 < 2*(r-1)) (x : Fiber 2 r) :
    ∃ L : ((ℕ → Bool) →₀ ℤ) →ₗ[ℤ] Additive (π_ 4 (Fiber 2 r) x), Function.Injective L := by
  suffices ContainsFree 4 x from this
  exact free_at (low_plane (setting 2 r hr le_rfl lo) rfl) (h _) x

private def HomologyRank (n d k : ℕ) : Prop :=
  Module.rank ℤ (Singular (@PlainFiniteHaefliger.Framed ⟨d⟩ n) k) = 2 ^ ℵ₀

private theorem homology_at {d : Shape} (low : Low d) (h : M.IndependentFamily d) :
    HomologyRank d.n d.d (d.n+d.p) :=
  sing_rank low (joint_many h)

theorem plane_homology_of (h : Obstruction) (r : ℕ) (hr : 2 ≤ r)
    (lo : 2 < 2*(r-1)) : Module.rank ℤ (Singular (Fiber 2 r) 4) = 2 ^ ℵ₀ := by
  suffices HomologyRank 2 (r-1) 4 from this
  let q := setting 2 r hr le_rfl lo
  exact homology_at (d := q) (low_plane q rfl) (h q)

theorem plane_spheres_of (h : Obstruction) (r : ℕ) (hr : 2 ≤ r)
    (lo : 2 < 2*(r-1)) :
    ∃ F : (ℕ → Bool) → C(Sph.Round 4, Fiber 2 r),
      (∀ b c, b ≠ c → ¬(F b).Homotopic (F c)) ∧
      ∀ b, ¬ ∃ g : C(Sph.ClosedBall 4, Fiber 2 r),
        ∀ z : Sph.Round 4, g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = F b z :=
  many_spheres (low_plane (setting 2 r hr le_rfl lo) rfl) (joint_many (h _))

#print axioms plane_rank_of
#print axioms plane_cardinality_of
#print axioms plane_free_of
#print axioms plane_homology_of
#print axioms plane_spheres_of

end HTOrbit.G
