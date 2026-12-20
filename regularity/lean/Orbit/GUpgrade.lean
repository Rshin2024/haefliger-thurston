import Orbit.GPlane
import Peak.Main

/-!
# Exact rigidity in codimension two and a conditional statement in higher dimension

At a chosen basepoint, either failure already occurs below 2n, or the
first failure has rank continuum at 2n. In the plane only the second
alternative can occur. The order-two plane follows from the sharp family.
-/
noncomputable section
namespace HTOrbit.G
open Cardinal
open scoped Topology TensorProduct

theorem early_or_full (d : Shape) (x : Space d) :
    (∃ i : ℕ, d.n+1 < i ∧ i < d.n+d.p ∧ Nontrivial (π_ i (Space d) x)) ∨ Low d := by
  let _ := reg d
  by_cases early : ∃ i : ℕ, d.n+1 < i ∧ i < d.n+d.p ∧ Nontrivial (π_ i (Space d) x)
  · exact .inl early
  right
  have hp := d.hp
  have lo (i : ℕ) (hi : i ≤ d.n+(d.p-1)) : Subsingleton (π_ i (Space d) x) := by
    by_cases le : i ≤ d.n+1
    · exact FinitePerfect.connectivity d.n (d.d+1) d.hn (Nat.succ_pos _) x i le
    exact not_nontrivial_iff_subsingleton.mp (fun h => early ⟨i,by omega,by omega,h⟩)
  have h := (HTEndpoint.through_iff_joint d.n (d.p-1) d.hn x).mp lo
  exact fun y i hi => (HTEndpoint.through_iff_joint d.n (d.p-1) d.hn y).mpr h i (by omega)

theorem dichotomy_of (h : Obstruction) (d : Shape) (x : Space d) :
    (∃ i : ℕ, d.n+1 < i ∧ i < d.n+d.p ∧ Nontrivial (π_ i (Space d) x)) ∨
    (Low d ∧
      Module.rank ℤ (Additive (π_ (d.n+d.p) (Space d) x)) = 2 ^ ℵ₀ ∧
      Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ (d.n+d.p) (Space d) x)) = 2 ^ ℵ₀) :=
  (early_or_full d x).imp_right (fun low =>
    ⟨low,rank low (joint_many (h d)) x,rank_Q low (h d) x⟩)

theorem plane_all_of (h : Obstruction) (r : ℕ) (hr : 2 ≤ r) (x : Fiber 2 r) :
    (∀ i : ℕ, i < 4 → Subsingleton (π_ i (Fiber 2 r) x)) ∧
    Nontrivial (π_ 4 (Fiber 2 r) x) ∧ #(π_ 4 (Fiber 2 r) x) = 2 ^ ℵ₀ ∧
    Module.rank ℤ (Additive (π_ 4 (Fiber 2 r) x)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ 4 (Fiber 2 r) x)) = 2 ^ ℵ₀ := by
  by_cases lo : 2 < 2*(r-1)
  · have low (i : ℕ) (hi : i < 4) : Subsingleton (π_ i (Fiber 2 r) x) :=
      FinitePerfect.connectivity 2 r (by decide) (by omega) x i (by omega)
    obtain ⟨i,a,b,ne⟩ := failure_at_of h 2 r hr le_rfl lo x
    obtain rfl : i = 4 := by omega
    exact ⟨low,ne,plane_cardinality_of h r hr lo x,plane_rank_of h r hr lo x⟩
  obtain rfl : r = 2 := by omega
  have q := SharpRange.sharp_c2 2 le_rfl x
  exact ⟨q.1,q.2.1,q.2.2,SharpRange.integral_rank 2 2 le_rfl (by decide) x 4 rfl,
    SharpRange.rational_rank 2 2 le_rfl (by decide) x 4 rfl⟩

theorem plane_spheres_all_of (h : Obstruction) (r : ℕ) (hr : 2 ≤ r) :
    ∃ F : (ℕ → Bool) → C(Sph.Round 4, Fiber 2 r),
      (∀ b c, b ≠ c → ¬(F b).Homotopic (F c)) ∧
      ∀ b, ¬ ∃ g : C(Sph.ClosedBall 4, Fiber 2 r),
        ∀ z : Sph.Round 4, g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = F b z := by
  by_cases lo : 2 < 2*(r-1)
  · exact plane_spheres_of h r hr lo
  obtain rfl : r = 2 := by omega
  exact SharpRange.spheres 2 2 le_rfl (by decide) 4 rfl

#print axioms dichotomy_of
#print axioms plane_all_of
#print axioms plane_spheres_all_of
end HTOrbit.G
