import Result.Sharp
import Gap.Main
import Endpoint.ESharp

/-! # The first extra degree at every order
The underlying space always uses the stated differentiability in both
directions. The comparison used at finite order is a homeomorphism. -/
noncomputable section
namespace RegularityProfile
open scoped Topology

theorem through_succ (r : ℕ∞) (hr : 1 ≤ r) (n : ℕ) (hn : 0 < n)
    (x : Fiber r hr n) (i : ℕ) (hi : i ≤ n+1) :
    Subsingleton (π_ i (Fiber r hr n) x) := by
  cases r using ENat.recTopCoe with
  | top => exact smooth_through n x i (by omega)
  | coe k =>
    cases k with
    | zero => norm_num at hr
    | succ d =>
      apply (PlainHaefliger.onHomotopy (atFiniteFiber d n) x i).subsingleton_congr.mpr
      exact FinitePerfect.connectivity n (d+1) hn (Nat.succ_pos d) _ i hi

theorem through_succ_fill (r : ℕ∞) (hr : 1 ≤ r) (n : ℕ) (hn : 0 < n) :
    Fill (Fiber r hr n) (n+1) := by
  cases r using ENat.recTopCoe with
  | top => exact fun i hi => smooth_fill n hn i (by omega)
  | coe k =>
    cases k with
    | zero => norm_num at hr
    | succ d =>
      apply carry_fill (atFiniteFiber d n)
      exact fun i hi => FinitePerfect.extension n (d+1) hn (Nat.succ_pos d) i hi

theorem by_dimension (n : ℕ) (hn : 0 < n) :
    (∀ r : ℕ∞, ∀ hr : 1 ≤ r, ∀ x : Fiber r hr n,
      ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Fiber r hr n) x)) ↔ n = 1 := by
  constructor
  · intro all
    by_contra h
    let e := atFiniteFiber 1 n
    let x := @basepoint (finite 1) n
    exact not_subsingleton_iff_nontrivial.mpr
      (SharpRange.sharp_c2 n (by omega) (e x)).2.1
      ((PlainHaefliger.onHomotopy e x (2*n)).subsingleton_congr.mp
        (all _ (finite 1).pos x (2*n) le_rfl))
  · intro e r hr x i hi
    exact through_succ r hr n hn x i (by omega)

theorem by_dimension_extensions (n : ℕ) (hn : 0 < n) :
    (∀ r : ℕ∞, ∀ hr : 1 ≤ r, ∀ i : ℕ, i ≤ 2*n →
      ∀ f : C(Sphere i,Fiber r hr n), Bounds f) ↔ n = 1 := by
  constructor
  · intro all
    by_contra h
    have h₁ := (exact_extensions 1 n (2*n) (by decide) (by omega)).mp
      (all _ (finite 1).pos)
    simp only [Nat.div_one] at h₁
    omega
  · intro e r hr i hi
    exact through_succ_fill r hr n hn i (by omega)

#print axioms through_succ
#print axioms through_succ_fill
#print axioms by_dimension
#print axioms by_dimension_extensions

end RegularityProfile
