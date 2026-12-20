import FactorUniform
import FactorPoincare

/-!
# Uniform conditional conclusion with the actual derivative L² seminorms

Jets use Euclidean tensor norms and the given continuous curry maps.
A compact unit-ball support is fixed. The Sobolev embedding, compactness,
and fixed point steps require no extra hypotheses on these seminorms.
-/

noncomputable section
namespace HaefligerThurston.Factor.Jets
open MeasureTheory Set Metric Word

variable {X G : Type*} [Group G] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.IsAddHaarMeasure]
  {V : ℕ → Type*} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
  [∀ k, FiniteDimensional ℝ (V k)]
  (D : ∀ k, V (k+1) →L[ℝ] X →L[ℝ] V k) {B : Set X}

theorem compact_homogeneous_box (hB : IsCompact B) (hb : B ⊆ closedBall (0:X) 1)
    (s : ℕ) (hs : Module.finrank ℝ X + 2 ≤ 2*s) (M : ℕ → ℝ) :
    IsCompact (box (fun i => homogeneous μ (D := D) hB (s+i)) M) :=
  compact_box (fun i => continuous_homogeneous μ (D := D) hB (s+i))
    (homogeneous_embedding μ D hB hb s hs) M

/-- Remaining assumptions are grouped in Available. The supplied constants
and first entries are uniform as required there. A common choice of moving
entries works simultaneously in every eligible derivative order. -/
theorem homogeneous_small_commutators (u : Schedule) {N : ℕ → G → ℝ} {S : Set G}
    (hB : IsCompact B) (hb : B ⊆ closedBall (0:X) 1)
    (hs : Module.finrank ℝ X + 2 ≤ 2*u.s)
    (h1 : (1:G) ∈ S) (hN : ∀ i, N i 1 = 0)
    (data : Available u (fun i => homogeneous μ (D := D) hB (u.s+i)) N S) :
    0 < u.c ∧ 0 < u.star ∧ u.cut 0 = u.star ∧ (∀ i, 0 < u.cut i ∧ 0 < u.bound i) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ u.star → ∃ left : List G,
      left.length = u.low + 2*u.patches ∧
      (∀ A ∈ left, ∀ i, N i A ≤ u.bound i * δ) ∧
      ∀ Y ∈ S, N 0 Y ≤ u.c * δ^17 → ∃ l : List (G × G),
        word l = Y ∧ l.map Prod.fst = left ∧
        (Y = 1 → ∀ z ∈ l, z.2 = 1) ∧
        ∀ z ∈ l, ∀ i, δ ≤ u.cut i → N i z.2 ≤ u.bound i * N i Y / δ^8 :=
  uniform_small_commutators u h1 hN (fun i => continuous_homogeneous μ (D := D) hB (u.s+i))
    (homogeneous_embedding μ D hB hb u.s hs) data

end HaefligerThurston.Factor.Jets
