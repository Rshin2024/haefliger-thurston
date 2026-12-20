import FactorOutput
import FactorFragment

/-!
# Principal estimate with the actual fragment transports

Only the two displayed principal equations and the pullback tensor bound
are input here. The support motion, cutoff sums, derivative, determinant,
and output-matrix estimates come from the constructed geometry. The
leading constant is selected before the derivative order.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry
open MeasureTheory

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

namespace Atlas

/-- A common majorant for the three geometric coefficients. -/
def Coefficients (a : Atlas X) (K L k C : ℝ) : Prop :=
  0 ≤ C ∧ 0 ≤ k ∧ L*(2*a.m+8) ≤ k ∧ 4*K ≤ k ∧
    (a.m:ℝ)*k*(1+inflation a.m) ≤ C ∧
    rate (2*a.m+1)*K ≤ C ∧ rate ((2*a.m+1)*Module.finrank ℝ X)*K ≤ C

omit [MeasurableSpace X] [BorelSpace X] in
lemma coefficients (a : Atlas X) {K : ℝ} (hK : 0 ≤ K) :
    ∃ L k C : ℝ, 0 ≤ L ∧ (∀ i x y, a.ρ i x ≤ a.ρ i y + L*‖x-y‖) ∧
      a.Coefficients K L k C := by
  obtain ⟨L,hL,hρ⟩ := a.cutoff_lip
  let k := L*(2*a.m+8) + 4*K
  let c₁ := (a.m:ℝ)*k*(1+inflation a.m)
  let c₂ := rate (2*a.m+1)*K
  let c₃ := rate ((2*a.m+1)*Module.finrank ℝ X)*K
  have hk : 0 ≤ k := by unfold k; positivity
  have h1 : 0 ≤ c₁ := by
    have := zero_le_one.trans (inflation_one a.m)
    unfold c₁; positivity
  have h2 : 0 ≤ c₂ := mul_nonneg (rate_nn _) hK
  have h3 : 0 ≤ c₃ := mul_nonneg (rate_nn _) hK
  exact ⟨L,k,c₁+c₂+c₃,hL,hρ,by positivity,hk,
    le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left (by positivity),
    show c₁ ≤ _ by linarith,show c₂ ≤ _ by linarith,show c₃ ≤ _ by linarith⟩

end Atlas

namespace Data
variable {a : Atlas X} {δ η ε : ℝ} {g : X → X} (b : Data a δ η ε g)

/-- The top-order systems indexed by I would typically be indexed by
ordered r-tuples of coordinate directions. -/
structure Principal {I : Type*} [Fintype I] (r : ℕ)
    (P : ℕ → X → Blocks I X) (U V : Fin a.m → X → Blocks I X) (u : X → ℝ) : Prop where
  initial : ∀ x, P 0 x = 0
  input : Continuous u
  inputSupport : HasCompactSupport u
  inputNonneg : ∀ x, 0 ≤ u x
  output : Continuous (P a.m)
  outputSupport : HasCompactSupport (P a.m)
  pull : ∀ i x, ‖V i x‖ ≤ ‖fderiv ℝ (b.T i) x‖^r * u (b.T i x)
  implicit_eq : ∀ i x, b.Qtop I i x (U i x) =
    (1+δ)⁻¹ • P i.val x - a.ψ i.val (b.T i x) • V i x
  explicit_eq : ∀ i x, P (i.val+1) x = P i.val x +
    (1+δ) • (a.ρ i (b.T i x) • V i x + b.Ftop I i x (U i x))

theorem principal_bound {K L k C : ℝ} (hL : 0 ≤ L)
    (hρ : ∀ i x y, a.ρ i x ≤ a.ρ i y + L*‖x-y‖) (hc : a.Coefficients K L k C)
    (he : ε ≤ K*δ^2) (he' : ε ≤ 1/4) {I : Type*} [Fintype I] {r : ℕ}
    {P : ℕ → X → Blocks I X} {U V : Fin a.m → X → Blocks I X} {u : X → ℝ}
    (h : b.Principal r P U V u) :
    size μ (fun x => ‖P a.m x‖) ≤ expansion (Module.finrank ℝ X) r C δ * size μ u := by
  obtain ⟨hc₀,hk,hkL,hkε,hcm,hcd,hcj⟩ := hc
  have hd := b.δpos
  have hε := b.εpos
  let n := Module.finrank ℝ X
  have hh (j : ℕ) (hj : rate j*K ≤ C) : rate j*ε ≤ C*δ^2 := by
    calc
      _ ≤ rate j*(K*δ^2) := mul_le_mul_of_nonneg_left he (rate_nn _)
      _ = rate j*K*δ^2 := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hj (sq_nonneg _)
  have hdiff (i : Fin a.m) (x : X) :=
    (((b.T_smooth i).2.differentiable (by simp)) x).hasFDerivAt
  have hj (i : Fin a.m) (x : X) :
      |(fderiv ℝ (b.T i).symm x).det| ≤ (1+δ)^n*(1+C*δ^2) :=
    (b.jacobian_bound μ i x).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hh _ hcj)) (by positivity))
  have hmove (i : Fin a.m) (x : X) : a.ρ i (b.T i x) ≤ a.ρ i x + k*δ :=
    (b.weight_motion hL hρ i x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hkL hd.le))
  have hsmall : 4*ε ≤ k*δ^2 := by
    linarith only [he, mul_le_mul_of_nonneg_right hkε (sq_nonneg δ)]
  apply fragmented_expansion μ n r b.T (fun i => fderiv ℝ (b.T i).symm) hdiff hj
    a.ρ (fun i x => a.ψ i.val (b.T i x)) (fun i => (a.smooth i).continuous)
    a.nonneg a.total (fun i x => a.ψ_bounds _ _) hmove hk hd.le
    (by linarith [b.δsmall]) hc₀ (by positivity : 0 ≤ 4*ε) (by linarith) hsmall hcm
    P V U (b.Qtop I) (b.Ftop I) h.initial h.output h.outputSupport
    (fun i x => (b.Ftop_upper I i x).trans (by linarith))
    (b.Qtop_lower I) h.implicit_eq h.explicit_eq h.input h.inputSupport
  intro i x
  apply (h.pull i x).trans
  apply mul_le_mul_of_nonneg_right _ (h.inputNonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (b.derivative_bound i x).trans (div_le_div_of_nonneg_right
    (add_le_add le_rfl (hh _ hcd)) (by positivity))

end Data
end HaefligerThurston.Factor.Geometry
