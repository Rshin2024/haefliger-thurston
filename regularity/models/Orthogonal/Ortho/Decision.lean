import Ortho.Boundary
import Ortho.Transport
import Result.Exact

/-!
# Classification and exact connectivity for the BO path fiber

The bounds use every point and include the component set. The sphere
formulation preserves the actual boundary values of each map.
-/
noncomputable section
namespace RegularityProfile.Ortho
open Cardinal
open scoped Topology TensorProduct

/-- The equivalence in the direction starting with an arbitrary
point of the orthogonal fiber. -/
def toLinearPi (n : ℕ) (r : ℕ∞) (hr : 1 ≤ r) (x : BOFiber r hr n) (i : ℕ) :
    π_ i (BOFiber r hr n) x ≃ π_ i (Fiber r hr n) ((atOrder n r hr).symm x) :=
  piEquiv (atOrder n r hr).symm x i

theorem through_iff (n : ℕ) (r : ℕ∞) (hr : 1 ≤ r) (x : BOFiber r hr n) (N : ℕ) :
    (∀ i : ℕ, i ≤ N → Subsingleton (π_ i (BOFiber r hr n) x)) ↔
    (∀ i : ℕ, i ≤ N → Subsingleton (π_ i (Fiber r hr n) ((atOrder n r hr).symm x))) :=
  forall_congr' fun i => imp_congr_right fun _ => (toLinearPi n r hr x i).subsingleton_congr

theorem pointwise (n : ℕ) (hn : 0 < n) (r : ℕ∞) (hr : 1 ≤ r) (x : BOFiber r hr n) :
    (∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (BOFiber r hr n) x)) ↔
      n = 1 ∨ r = 1 ∨ r = ⊤ :=
  (through_iff n r hr x _).trans (RegularityProfile.pointwise n hn r hr _)

theorem every_pair (n : ℕ) (hn : 0 < n) (r : ℕ∞) (hr : 1 ≤ r) :
    (∀ x : BOFiber r hr n, ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (BOFiber r hr n) x)) ↔
      n = 1 ∨ r = 1 ∨ r = ⊤ :=
  ⟨fun h => (pointwise n hn r hr _).mp (h (@orthogonalPoint ⟨r,hr⟩ n)),
    fun h x => (pointwise n hn r hr x).mpr h⟩

theorem sphere_pair (n : ℕ) (hn : 0 < n) (r : ℕ∞) (hr : 1 ≤ r) :
    (∀ i : ℕ, i ≤ 2*n →
      ∀ f : C(↥(Metric.sphere (0 : E (i+1)) 1), BOFiber r hr n),
        ∃ g : C(↥(Metric.closedBall (0 : E (i+1)) 1), BOFiber r hr n),
          ∀ z : ↥(Metric.sphere (0 : E (i+1)) 1),
            g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z) ↔
      n = 1 ∨ r = 1 ∨ r = ⊤ :=
  (fill_iff (atOrder n r hr) (2*n)).trans (RegularityProfile.sphere_pair n hn r hr)

theorem classification (r : ℕ∞) (hr : 1 ≤ r) :
    (∀ n : ℕ, 0 < n → ∀ x : BOFiber r hr n, ∀ i : ℕ, i ≤ 2*n →
      Subsingleton (π_ i (BOFiber r hr n) x)) ↔ r = 1 ∨ r = ⊤ := by
  constructor
  · intro h
    exact ((every_pair 2 (by decide) r hr).mp (h 2 (by decide))).resolve_left (by decide)
  · exact fun h n hn => (every_pair n hn r hr).mpr (.inr h)

theorem sphere_classification (r : ℕ∞) (hr : 1 ≤ r) :
    (∀ n : ℕ, 0 < n → ∀ i : ℕ, i ≤ 2*n → ∀ f : C(Sphere i,BOFiber r hr n), Bounds f) ↔
      r = 1 ∨ r = ⊤ := by
  constructor
  · intro h
    exact ((sphere_pair 2 (by decide) r hr).mp (h 2 (by decide))).resolve_left (by decide)
  · exact fun h n hn => (sphere_pair n hn r hr).mpr (.inr h)

theorem zero_contractible (r : ℕ∞) (hr : 1 ≤ r) :
    ContractibleSpace (BOFiber r hr 0) := by
  let : ContractibleSpace (Fiber r hr 0) := RegularityProfile.zero_contractible r hr
  exact (atOrder 0 r hr).symm.contractibleSpace

theorem with_zero (n : ℕ) (r : ℕ∞) (hr : 1 ≤ r) :
    (∀ x : BOFiber r hr n, ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (BOFiber r hr n) x)) ↔
      n ≤ 1 ∨ r = 1 ∨ r = ⊤ := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact iff_of_true (fun x => (through_iff 0 r hr x _).mpr
      (@Audit.through_zero ⟨r,hr⟩ _)) (.inl (by decide))
  rw [every_pair n hn r hr, show n ≤ 1 ↔ n = 1 by omega]

theorem sphere_with_zero (n : ℕ) (r : ℕ∞) (hr : 1 ≤ r) :
    (∀ i : ℕ, i ≤ 2*n → ∀ f : C(Sphere i,BOFiber r hr n), Bounds f) ↔
      n ≤ 1 ∨ r = 1 ∨ r = ⊤ := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact iff_of_true (fun i _ => (extensions_iff (atOrder 0 r hr)).mpr
      (RegularityProfile.zero_extends r hr i)) (.inl (by decide))
  rw [show n ≤ 1 ↔ n = 1 by omega]
  exact sphere_pair n hn r hr

theorem at_one (n : ℕ) (hn : 0 < n) (x : BOFiber 1 le_rfl n) (i : ℕ) :
    Subsingleton (π_ i (BOFiber 1 le_rfl n) x) :=
  (toLinearPi n 1 le_rfl x i).subsingleton_congr.mpr (RegularityProfile.at_one n hn _ i)

theorem one_fill (n : ℕ) (hn : 0 < n) (k : ℕ) : Fill (BOFiber 1 le_rfl n) k :=
  (fill_iff (atOrder n 1 le_rfl) k).mpr (RegularityProfile.one_fill n hn k)

theorem through_succ (r : ℕ∞) (hr : 1 ≤ r) (n : ℕ) (hn : 0 < n)
    (x : BOFiber r hr n) (i : ℕ) (hi : i ≤ n+1) :
    Subsingleton (π_ i (BOFiber r hr n) x) :=
  (toLinearPi n r hr x i).subsingleton_congr.mpr
    (RegularityProfile.through_succ r hr n hn _ i hi)

end RegularityProfile.Ortho
