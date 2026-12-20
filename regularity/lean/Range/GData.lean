import Range.GBase

/-! # Local data for filling a simplex of chart restrictions -/
noncomputable section
namespace HTRange.Geo
open FiniteTransport Critical.Component Metric

def rim (h : ℕ) := {t : Δ h | ∃ i, t.val i = 0}

/-- The preliminary extension can lose injectivity or positivity in the core. -/
structure Field (r h : ℕ) {n : ℕ} (K : Set (E n)) where
  f : Δ h → E n → E n
  jets : Jets r f
  scalar : ∀ t x, x ∈ K → ∃ a : ℝ, fderiv ℝ (f t) x =
    a • ContinuousLinearMap.id ℝ (E n)
  flat : ∀ t x y, segment ℝ x y ⊆ K →
    fderiv ℝ (f t) y = fderiv ℝ (f t) x
  positive : ∀ t ∈ rim h, ∀ x ∈ K, ∃ a : ℝ, 0 < a ∧
    fderiv ℝ (f t) x = a • ContinuousLinearMap.id ℝ (E n)
  inj : ∀ t ∈ rim h, Set.InjOn (f t) K

structure Pieces (m : ℕ) {n : ℕ} (K : Set (E n)) where
  c : Fin m → E n
  R : Fin m → ℝ
  pos : ∀ i, 0 < R i
  sep : Pairwise fun i j => Disjoint (closedBall (c i) (R i)) (closedBall (c j) (R j))
  cover : K ⊆ ⋃ i, ball (c i) (R i)

variable {n h m r : ℕ} {K : Set (E n)}

structure Collar (F : Field r h K) (P : Pieces m K) where
  S : Set (Δ h)
  compact : IsCompact S
  around : rim h ⊆ interior S
  η : ℝ
  pos : 0 < η
  lam : Δ h → Fin m → ℝ
  cont : ∀ i, Continuous (fun t => lam t i)
  lower : ∀ t i, 4 * η < lam t i
  inj : ∀ t ∈ S, Set.InjOn (F.f t) (⋃ i, closedBall (P.c i) (P.R i))
  bound : ∀ t ∈ S, ∀ i, ∀ x ∈ closedBall (P.c i) (P.R i),
    ‖fderiv ℝ (F.f t) x - lam t i • ContinuousLinearMap.id ℝ (E n)‖ ≤ η
  positive : ∀ t ∈ S, ∀ x ∈ K, ∃ a : ℝ, 0 < a ∧
    fderiv ℝ (F.f t) x = a • ContinuousLinearMap.id ℝ (E n)


variable {F : Field r h K} {P : Pieces m K}

structure Motion (D : Collar F P) where
  b : Δ h → Fin m → E n
  cont : ∀ i, Continuous (fun t => b t i)
  v : Δ h → ℝ
  cv : Continuous v
  hv : ∀ t, v t ∈ Set.Icc 0 1
  core : ∀ t, v t < 1 → t ∈ D.S
  zero : ∀ t, v t = 0 → ∀ i, b t i = F.f t (P.c i)
  s : Δ h → ℝ
  cs : Continuous s
  hs : ∀ t, s t ∈ Set.Ioc 0 1
  edge : ∀ t ∈ rim h, v t = 0 ∧ s t = 1
  sep : ∀ t, 0 < v t → ∀ i j, i ≠ j →
    s t * ((D.lam t i + D.η)*P.R i) + s t * ((D.lam t j + D.η)*P.R j) <
      dist (b t i) (b t j)

def Motion.run {D : Collar F P} (B : Motion D) (i : Fin m) (t : Δ h) (x : E n) :=
  B.b t i + B.s t • ((1-B.v t) • (F.f t x - F.f t (P.c i)) +
    B.v t • D.lam t i • (x-P.c i))

end HTRange.Geo
