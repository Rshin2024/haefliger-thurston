import Pair.GIndex
import Peak.Main

/-!
# A common statement for the two sides of the dimension threshold

The degree is carried as an abstract index so each branch can use its
own arithmetic form of the answer. All groups are based at actual
points of the fat realization's derivative path fiber.
-/
noncomputable section
namespace HTPair.G
open Cardinal
open scoped Topology TensorProduct

abbrev Round (k : ℕ) := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k+1))) 1)
abbrev Disk (k : ℕ) := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k+1))) 1)

def Extends {Y : Type} [TopologicalSpace Y] {k : ℕ} (f : C(Round k,Y)) : Prop :=
  ∃ g : C(Disk k,Y), ∀ z : Round k,
    g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z

/-- The sphere family is independent of the choice of basepoint. -/
structure Facts (n r k : ℕ) [Nontrivial (Fin k)] : Prop where
  first : ∀ x : Fiber n r,
    (∀ i : ℕ, i < k → Subsingleton (π_ i (Fiber n r) x)) ∧
      Nontrivial (π_ k (Fiber n r) x) ∧ #(π_ k (Fiber n r) x) = 2 ^ ℵ₀
  integral : ∀ x : Fiber n r, Module.rank ℤ (Additive (π_ k (Fiber n r) x)) = 2 ^ ℵ₀
  rational : ∀ x : Fiber n r, Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ k (Fiber n r) x)) = 2 ^ ℵ₀
  free : ∀ x : Fiber n r, ∃ L : ((ℕ → Bool) →₀ ℤ) →ₗ[ℤ]
    Additive (π_ k (Fiber n r) x), Function.Injective L
  homology : Module.rank ℤ ↥((TopCat.toSSet.obj (TopCat.of (Fiber n r))).homology
    (ModuleCat.of ℤ ℤ) k) = 2 ^ ℵ₀
  spheres : ∃ F : (ℕ → Bool) → C(Round k, Fiber n r),
    (∀ b c, b ≠ c → ¬(F b).Homotopic (F c)) ∧ ∀ b, ¬ Extends (F b)

theorem large_dimension (n r k : ℕ) [Nontrivial (Fin k)]
    (hr : 2 ≤ r) (hi : 2*(r-1) ≤ n)
    (hk : k = n+((n-1)/(r-1)+1)) : Facts n r k := by
  subst k
  exact ⟨SharpRange.first n r hr hi,
    fun x => SharpRange.integral_rank n r hr hi x _ rfl,
    fun x => SharpRange.rational_rank n r hr hi x _ rfl,
    fun x => SharpRange.free_subgroup n r hr hi x _ rfl,
    SharpRange.homology n r hr hi,SharpRange.spheres n r hr hi _ rfl⟩

end HTPair.G
