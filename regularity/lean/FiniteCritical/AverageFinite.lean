import FiniteCritical.AverageTest
import FiniteCritical.Spectral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
The finite-dimensional error in (4) costs an arbitrarily small multiple
of the highest uniform seminorm plus a fixed lower-order seminorm, as in (9).
-/
noncomputable section

open MeasureTheory
open scoped InnerProductSpace
namespace Critical.Average

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} {K : Set E}

/-- A single real coordinate of a Sobolev jet over a compact set. A lower
order coordinate is bounded by both scales. At top order we keep one
unit directional derivative and its C¹ primitive, bounded by the lower scale. -/
inductive Component (K : Set E) (a b : ℝ) (z : Lp ℝ 2 μ) : Prop where
  | low (q : E → ℝ) (hz : (z : E → ℝ) =ᵐ[μ] q) (hs : ∀ x ∉ K, q x = 0)
      (ha : ∀ x, ‖q x‖ ≤ a) (hb : ∀ x, ‖q x‖ ≤ b)
  | top (v : E → ℝ) (d : E) (hd : ‖d‖ ≤ 1) (hv : ContDiff ℝ 1 v)
      (hs : ∀ x ∉ K, v x = 0) (hz : (z : E → ℝ) =ᵐ[μ] fun x => fderiv ℝ v x d)
      (ha : ∀ x, ‖fderiv ℝ v x d‖ ≤ a) (hb : ∀ x, ‖v x‖ ≤ b)

variable [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem Component.norm_le (hK : IsCompact K) {a b : ℝ} (ha : 0 ≤ a)
    {z : Lp ℝ 2 μ} (h : Component K a b z) :
    ‖z‖ ≤ Real.sqrt (μ.real K) * a := by
  cases h with
  | low q hz hs hq _ => exact norm_of_supported hK hz hs ha hq
  | top v d _ _ hs hz hq _ =>
    have ht : tsupport v ⊆ K := closure_minimal
      (fun x hx => by by_contra h; exact hx (hs x h)) hK.isClosed
    refine norm_of_supported hK hz ?_ ha hq
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (mt (@ht x) hx)]
    rfl

theorem weak_component (hK : IsCompact K) (ψ : Lp ℝ 2 μ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
      ∀ z : Lp ℝ 2 μ, Component K a b z → ‖⟪ψ, z⟫_ℝ‖ ≤ γ*a + C*b := by
  obtain ⟨C, hC, hc⟩ := weak_deriv hK ψ hγ
  let D := ‖ψ‖ * Real.sqrt (μ.real K)
  refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
  intro a b ha hb z hz
  cases hz with
  | low q he hs _ hq =>
    calc
      _ ≤ ‖ψ‖ * ‖z‖ := by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
      _ ≤ ‖ψ‖ * (Real.sqrt (μ.real K) * b) :=
        mul_le_mul_of_nonneg_left (norm_of_supported hK he hs hb hq) (norm_nonneg _)
      _ = D*b := (mul_assoc _ _ _).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_right (le_max_right _ _) hb).trans
        (le_add_of_nonneg_left (mul_nonneg hγ.le ha))
  | top v d hd hv hs he ht hl =>
    exact (hc z v d a b ha hb hd hv hs he ht hl).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hb) _)

/-- Estimate (9) with no hypothesis on moduli of continuity of the top jet.
The scalar test functions are allowed to be arbitrary members of L². -/
theorem finite_rank_control (hK : IsCompact K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : Spectral.HasFiniteRank T)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
      ∀ z : Lp ℝ 2 μ, Component K a b z → ‖T z‖ ≤ γ*a + C*b := by
  obtain ⟨V, hdim, hV⟩ := hT
  let n := Module.finrank ℝ V
  let e := stdOrthonormalBasis ℝ V
  let η := γ / (n + 1 : ℝ)
  have hη : 0 < η := by unfold η; positivity
  let ψ : Fin n → Lp ℝ 2 μ := fun i => T.adjoint (e i)
  choose C hC hc using fun i => weak_component hK (ψ i) hη
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  intro a b ha hb z hz
  let y : V := ⟨T z, hV z⟩
  have hi (i : Fin n) : ‖(e.repr y) i • e i‖ ≤ η*a + C i*b := by
    have eq : (e.repr y) i = ⟪ψ i, z⟫_ℝ := by
      rw [OrthonormalBasis.repr_apply_apply, Submodule.coe_inner]
      exact (T.adjoint_inner_left z (e i)).symm
    rw [norm_smul, eq, e.norm_eq_one, mul_one]
    exact hc i a b ha hb z hz
  have hmul : (n : ℝ) * η ≤ γ := by
    calc
      _ ≤ ((n : ℝ) + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = _ := by unfold η; rw [mul_div_cancel₀ _ (by positivity)]
  calc
    ‖T z‖ = ‖y‖ := rfl
    _ = ‖∑ i : Fin n, (e.repr y) i • e i‖ := by rw [e.sum_repr]
    _ ≤ ∑ i : Fin n, ‖(e.repr y) i • e i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, (η*a + C i*b) := Finset.sum_le_sum (fun i _ => hi i)
    _ = (n : ℝ) * η * a + (∑ i, C i)*b := by
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_mul,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hmul ha) _
end

end Critical.Average
