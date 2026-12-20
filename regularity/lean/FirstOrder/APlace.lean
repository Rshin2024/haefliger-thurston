import FirstOrder.ATime
import FirstOrder.ASim

/-! # Chart costs and disjoint placements of arrays -/
noncomputable section
namespace HTFirst.A
open FiniteTransport Filter Metric

abbrev Joint (n k : ℕ) := (Parameters k × Parameters k) × E n

variable {n k : ℕ} {I T : Type}

/-- A bound on the joint extension of a retimed row. -/
structure Extends (P : ℝ) (x : Row n k) (F : Joint n k → E n) : Prop where
  smooth : ContDiff ℝ 1 F
  value : ∀ a b : Δ k, ∀ y, F ((a.val,b.val),y) = x.val (rho a) (rho b) y - y
  off : ∀ z, P < ‖z.2‖ → F z = 0
  bound : ∀ z, ‖F z‖ ≤ P
  deriv : ∀ z, ‖fderiv ℝ F z‖ ≤ P
  spatial : ∀ ε : ℝ, Bound x ε → ∀ z v, ‖fderiv ℝ F z (0,v)‖ ≤ ε * ‖v‖

/-- The cost covers each vertex restriction of at most the original degree. -/
def Fit (P : ℝ) (x : Row n k) : Prop :=
  ∀ m : ℕ, m ≤ k → ∀ u : Fin (m+1) → Fin (k+1),
    ∃ F, Extends P (FiniteTransport.take u x) F

/-- Physical radius is the chart scale times its unscaled cost. -/
structure Place (n : ℕ) (I T : Type) where
  c : I → T → E n
  l : I → T → ℝ
  P : I × T → ℝ
  active : I → T → Prop
  hl : ∀ i t, 0 < l i t
  hP : ∀ z, 1 ≤ P z
  sep : ∀ i, Pairwise (fun s t => active i s → active i t →
    Disjoint (closedBall (c i s) (l i s * P (i,s))) (closedBall (c i t) (l i t * P (i,t))))
  bdd : ∀ i, ∃ R : ℝ, ∀ t, active i t → ‖c i t‖ + l i t * P (i,t) ≤ R
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ z : I × T in cofinite,
    active z.1 z.2 → l z.1 z.2 * P z ≤ ε

def Place.ball (L : Place n I T) (i : I) (t : T) : Set (E n) :=
  closedBall (L.c i t) (L.l i t * L.P (i,t))

def Place.chart (L : Place n I T) (i : I) (t : T) : Equiv.Perm (E n) :=
  sim (L.c i t) (L.l i t) (L.hl i t)

structure Scaled (P : ℝ) (x : Row n k) (c : E n) (l : ℝ) (hl : 0 < l)
    (F : Joint n k → E n) : Prop where
  smooth : ContDiff ℝ 1 F
  value : ∀ a b : Δ k, ∀ y, F ((a.val,b.val),y) =
    sim c l hl (x.val (rho a) (rho b) ((sim c l hl).symm y)) - y
  off : ∀ z, z.2 ∉ closedBall c (l * P) → F z = 0
  bound : ∀ z, ‖F z‖ ≤ l * P
  deriv : ∀ ε : ℝ, Bound x ε → ∀ z, ‖fderiv ℝ F z‖ ≤ l * P + ε
  spatial : ∀ ε : ℝ, Bound x ε → ∀ z v, ‖fderiv ℝ F z (0,v)‖ ≤ ε * ‖v‖

structure Glued (L : Place n I T) (x : Arr n (I × T) k) (i : I)
    (F : Joint n k → E n) : Prop where
  smooth : ContDiff ℝ 1 F
  value : ∀ t, L.active i t → ∀ a b : Δ k, ∀ y, y ∈ L.ball i t →
    F ((a.val,b.val),y) =
      L.chart i t ((x.val (i,t)).val (rho a) (rho b) ((L.chart i t).symm y)) - y
  off : ∀ z, (∀ t, L.active i t → z.2 ∉ L.ball i t) → F z = 0
  spatial : ∀ ε : ℝ, 0 ≤ ε → (∀ t, Bound (x.val (i,t)) ε) →
    ∀ z v, ‖fderiv ℝ F z (0,v)‖ ≤ ε * ‖v‖

end HTFirst.A
