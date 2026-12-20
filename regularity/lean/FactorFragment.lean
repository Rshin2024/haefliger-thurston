import FactorPatch
import FactorSharp
import FactorLeading

/-!
# From the coupled top derivative equations to the sharp expansion bound

The lower-order terms are excluded here. In the application they are
estimated separately by interpolation and the chain rule.
-/

noncomputable section
namespace HaefligerThurston.Factor
open MeasureTheory

variable {m : ℕ} {C δ ε k : ℝ}

lemma partition_bounds {X : Type*} [TopologicalSpace X] (T : Fin m → X ≃ₜ X)
    (ρ : Fin m → X → ℝ) (hs : ∀ x, ∑ i, ρ i x ≤ 1)
    (hmove : ∀ i x, ρ i (T i x) ≤ ρ i x + k*δ)
    (hk : 0 ≤ k) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hε : ε ≤ k*δ^2) (hC : (m:ℝ)*k*(1+inflation m) ≤ C) :
    (∀ x, ∑ i, (ρ i (T i x) + inflation m*ε) ≤ 1+C*δ) ∧
    (∀ x, ∑ i, (ρ i x + inflation m*ε) ≤ 1+C*δ^2) := by
  have hi := zero_le_one.trans (inflation_one m)
  have hl : (m:ℝ) * (inflation m * ε) ≤ m*k*inflation m*δ^2 := by
    linarith only [mul_le_mul_of_nonneg_left hε
      (show 0 ≤ (m:ℝ)*inflation m by positivity)]
  constructor
  · intro x
    have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmove i x)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at he ⊢
    linarith only [he, hs x, hl, mul_le_mul_of_nonneg_right hC hd,
      mul_le_mul_of_nonneg_left (show δ^2 ≤ δ by nlinarith)
        (show 0 ≤ (m:ℝ)*k*inflation m by positivity)]
  · intro x
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linarith only [hs x, hl, mul_le_mul_of_nonneg_right hC (sq_nonneg δ),
      (show 0 ≤ (m:ℝ)*k*δ^2 by positivity)]

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coefficient has r only in the power of the derivative bound.
All variation of the weights, errors in the top equations, and Jacobian
bounds act outside that power. -/
theorem fragmented_expansion (μ : Measure X) [μ.IsAddHaarMeasure] (n r : ℕ)
    (T : Fin m → X ≃ₜ X) (T' : Fin m → X → X →L[ℝ] X)
    (hdiff : ∀ i x, HasFDerivAt (T i).symm (T' i x) x)
    (hjac : ∀ i x, |(T' i x).det| ≤ (1+δ)^n * (1+C*δ^2))
    (ρ ψ : Fin m → X → ℝ)
    (hρ : ∀ i, Continuous (ρ i)) (hρ₀ : ∀ i x, 0 ≤ ρ i x)
    (hρ₁ : ∀ x, ∑ i, ρ i x ≤ 1) (hψ : ∀ i x, |ψ i x| ≤ 1)
    (hmove : ∀ i x, ρ i (T i x) ≤ ρ i x + k*δ)
    (hk : 0 ≤ k) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hε : ε ≤ k*δ^2)
    (hC : (m:ℝ)*k*(1+inflation m) ≤ C)
    (P : ℕ → X → E) (V U : Fin m → X → E)
    (Q F : Fin m → X → E →L[ℝ] E)
    (hz : ∀ x, P 0 x = 0) (hP : Continuous (P m)) (hkP : HasCompactSupport (P m))
    (hf : ∀ i x, ‖F i x‖ ≤ ε/2) (hq : ∀ i x v, ‖v‖ ≤ 2*‖Q i x v‖)
    (ht : ∀ i x, Q i x (U i x) = (1+δ)⁻¹ • P i.val x - ψ i x • V i x)
    (hs : ∀ i x, P (i.val+1) x = P i.val x +
      (1+δ) • (ρ i (T i x) • V i x + F i x (U i x)))
    {u : X → ℝ} (hu : Continuous u) (hku : HasCompactSupport u)
    (hv : ∀ i x, ‖V i x‖ ≤ ((1+C*δ^2)/(1+δ))^r * u (T i x)) :
    size μ (fun x => ‖P m x‖) ≤ expansion n r C δ * size μ u := by
  have hl : 0 < 1+δ := by positivity
  have hi := zero_le_one.trans (inflation_one m)
  have hw : ∀ i x, 0 ≤ ρ i x + inflation m * ε :=
    fun i x => add_nonneg (hρ₀ i x) (mul_nonneg hi he)
  have hr : ∀ i x, ρ i x ≤ 1 := by
    intro i x
    exact (Finset.single_le_sum (f := fun j => ρ j x) (fun j _ => hρ₀ j x)
      (Finset.mem_univ i)).trans (hρ₁ x)
  obtain ⟨ha,hb⟩ := partition_bounds T ρ hρ₁ hmove hk hd hd' hε hC
  unfold expansion
  apply sharp_transport μ T T' hdiff hjac (by positivity) (by positivity) (by positivity)
    (by positivity) (fun i x => ρ i x + inflation m*ε)
    (fun i => (hρ i).add continuous_const) hw ha hb hu hku hP.norm
    (hkP.comp_left (g := fun v => ‖v‖) norm_zero) (fun x => norm_nonneg _)
  intro x
  have hz' : ‖P 0 x‖ = 0 := by rw [hz, norm_zero]
  have h := patch_chain hl.le he he' (fun j => ‖P j x‖) hz' m
    (fun i => ρ i (T i x)) (fun i => ‖V i x‖) (fun i => hr _ _)
    (fun i => norm_nonneg _) (fun i =>
      patch_step hl (hρ₀ i _) (hψ i x) he (hf i x) (hq i x) (ht i x) (hs i x))
  apply h.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hl.le
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (((1+C*δ^2)/(1+δ))^r)]
  exact mul_le_mul_of_nonneg_left (hv i x) (hw i _)

end HaefligerThurston.Factor
