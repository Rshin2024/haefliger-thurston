import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.StdSimplex

/-! # The finite test-point minimax step

A compact convex set of vectors meets a lower orthant if, for each
probability vector, some vector in the set has small weighted average.
The test-point type may be empty.
-/

namespace Critical.Allocation

variable {I : Type*}

/-- A linear functional bounded above on a lower orthant is positive. -/
private theorem positive_of_lower_orthant_bound
    (f : StrongDual ℝ (I → ℝ)) (z : I → ℝ) (b : ℝ)
    (hb : ∀ x ∈ Set.Iic z, f x < b) :
    ∀ x : I → ℝ, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  by_contra! hn
  let c := (f z - b) / f x
  have hc : 0 ≤ c := div_nonneg_of_nonpos
    (sub_nonpos.mpr (hb z (Set.mem_Iic.mpr le_rfl)).le) hn.le
  have h := hb (z - c • x) (sub_le_self z (smul_nonneg hc hx))
  rw [map_sub, map_smul, smul_eq_mul, show c * f x = f z - b from
    div_mul_cancel₀ (f z - b) hn.ne, sub_sub_cancel] at h
  exact lt_irrefl _ h

/-- Finite minimax for real vectors. Its proof uses strict convex separation. -/
theorem finite_minimax [Fintype I] (K : Set (I → ℝ)) (θ : ℝ)
    (hne : K.Nonempty) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hdual : ∀ w ∈ stdSimplex ℝ I, ∃ v ∈ K, ∑ i, w i * v i ≤ θ) :
    ∃ v ∈ K, ∀ i, v i ≤ θ := by
  classical
  let z : I → ℝ := fun _ => θ
  suffices h : ¬ Disjoint (Set.Iic z) K by
    obtain ⟨v, hv, hvK⟩ := Set.not_disjoint_iff.mp h
    exact ⟨v, hvK, hv⟩
  intro hd
  obtain ⟨f, b, c, hb, hbc, hc⟩ :=
    geometric_hahn_banach_closed_compact (convex_Iic z) isClosed_Iic hconv hK hd
  have hsep : ∀ y ∈ K, f z < f y :=
    fun y hy => (hb z (Set.mem_Iic.mpr le_rfl)).trans (hbc.trans (hc y hy))
  let a : I → ℝ := fun i => f (Pi.single i 1)
  have ha : ∀ i, 0 ≤ a i := fun i =>
    positive_of_lower_orthant_bound f z b hb _ (Pi.single_nonneg.mpr zero_le_one)
  have hdot (y : I → ℝ) : f y = ∑ i, a i * y i := by
    calc
      f y = f (∑ i, y i • Pi.single i (1 : ℝ)) := congrArg f (pi_eq_sum_univ' y)
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, a, mul_comm]
  let m := ∑ i, a i
  have hm : 0 < m := by
    have hn : 0 ≤ m := Finset.sum_nonneg fun i _ => ha i
    refine lt_of_le_of_ne hn ?_
    intro he
    have hz : ∀ i ∈ Finset.univ, a i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).mp he.symm
    have hf (y : I → ℝ) : f y = 0 := by
      rw [hdot]
      exact Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
    obtain ⟨y, hy⟩ := hne
    have hf' := hsep y hy
    rw [hf z, hf y] at hf'
    exact lt_irrefl _ hf'
  let w : I → ℝ := fun i => m⁻¹ * a i
  have hw : w ∈ stdSimplex ℝ I := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hm.le) (ha i), ?_⟩
    change (∑ i, m⁻¹ * a i) = 1
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hm.ne'
  obtain ⟨v, hv, hvw⟩ := hdual w hw
  have hv' : m⁻¹ * f v ≤ θ := by
    rw [hdot, Finset.mul_sum]
    simpa only [w, mul_assoc] using hvw
  have hθ : f z = m * θ := by
    rw [hdot]
    exact (Finset.sum_mul _ _ _).symm
  exact (hsep v hv).not_ge (hθ ▸ (inv_mul_le_iff₀ hm).mp hv')

end Critical.Allocation
