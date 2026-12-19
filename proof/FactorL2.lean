import FactorTameChain
import FactorDSharp

/-!
# Elementary L² bounds and the inhomogeneous size on ordered derivatives
-/

noncomputable section
namespace HaefligerThurston.Factor
open MeasureTheory Set
open scoped ContDiff

section L2
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

lemma lincomb_sq {J : Type*} (s : Finset J) (w : X → ℝ) (b : J → ℝ) (u : J → X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hi : ∀ i ∈ s, Integrable (fun x => u i x ^ 2) μ)
    (h : ∀ x, w x ≤ ∑ i ∈ s, b i * u i x) :
    (∫ x, w x ^ 2 ∂μ) ≤ (∑ i ∈ s, b i ^ 2) * ∑ i ∈ s, ∫ x, u i x ^ 2 ∂μ := by
  rw [← integral_finsetSum _ hi, ← integral_const_mul]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((integrable_finsetSum _ hi).const_mul _)
  exact Filter.Eventually.of_forall fun x =>
    (pow_le_pow_left₀ (hw x) (h x) 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq s b (fun i => u i x))

lemma binary_sq {w u v : X → ℝ} {a b : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hu : Integrable (fun x => u x ^ 2) μ)
    (hv : Integrable (fun x => v x ^ 2) μ)
    (h : ∀ x, w x ≤ a * u x + b * v x) :
    (∫ x, w x ^ 2 ∂μ) ≤
      2 * (a^2 * (∫ x, u x ^ 2 ∂μ) + b^2 * ∫ x, v x ^ 2 ∂μ) := by
  have hi : Integrable (fun x => a^2 * u x ^ 2 + b^2 * v x ^ 2) μ :=
    (hu.const_mul _).add (hv.const_mul _)
  have hh : (∫ x, w x ^ 2 ∂μ) ≤
      ∫ x, 2 * (a^2 * u x ^ 2 + b^2 * v x ^ 2) ∂μ := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (hi.const_mul _)
    apply Filter.Eventually.of_forall
    intro x
    apply (pow_le_pow_left₀ (hw x) (h x) 2).trans
    nlinarith only [sq_nonneg (a*u x - b*v x)]
  rwa [integral_const_mul, integral_add (hu.const_mul _) (hv.const_mul _),
    integral_const_mul, integral_const_mul] at hh

lemma array_sq {J V : Type*} [Fintype J] [NormedAddCommGroup V]
    (F : X → Geometry.Blocks J V)
    (hi : ∀ i, Integrable (fun x => ‖F x i‖^2) μ)
    {B : ℝ} (h : ∀ i, (∫ x, ‖F x i‖^2 ∂μ) ≤ B) :
    (∫ x, ‖F x‖^2 ∂μ) ≤ Fintype.card J * B := by
  have he (x : X) : ‖F x‖^2 = ∑ i, ‖F x i‖^2 := PiLp.norm_sq_eq_of_L2 _ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply (Finset.sum_le_sum (fun i _ => h i)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end L2

section Compact
variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

lemma square_integrable {f : X → V} (hc : Continuous f) (hk : HasCompactSupport f) :
    Integrable (fun x => ‖f x‖^2) μ :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (hk.comp_left (g := fun y => ‖y‖^2) (by simp))

end Compact

namespace Coordinates
variable {I : Type*} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]

def total (r : ℕ) (g : Space I → Space I) := ∑ k ∈ Finset.range (r+1), orderNorm μ k g

omit [μ.IsAddHaarMeasure] in
lemma order_nn (r : ℕ) (g : Space I → Space I) : 0 ≤ orderNorm μ r g := Real.sqrt_nonneg _

omit [μ.IsAddHaarMeasure] in
lemma total_nn (r : ℕ) (g : Space I → Space I) : 0 ≤ total μ r g :=
  Finset.sum_nonneg fun _ _ => order_nn ..

omit [μ.IsAddHaarMeasure] in
lemma order_le_total {r k : ℕ} (h : k ≤ r) (g : Space I → Space I) :
    orderNorm μ k g ≤ total μ r g :=
  Finset.single_le_sum (f := fun i => orderNorm μ i g) (fun _ _ => order_nn ..)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

omit [μ.IsAddHaarMeasure] in
lemma order_sq (r : ℕ) (g : Space I → Space I) :
    (orderNorm μ r g)^2 = ∫ x, ‖components I g r x‖^2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

lemma component_compact {g : Space I → Space I} (hk : HasCompactSupport g) (r : ℕ) :
    HasCompactSupport (components I g r) := by
  apply HasCompactSupport.intro hk.isCompact
  apply components_support (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (subset_tsupport g hn)

lemma total_to_order {B : Set (Space I)} [Nonempty I]
    (hB : IsCompact B) (hb : B ⊆ Metric.closedBall (0:Space I) 1) (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : Space I → Space I, ContDiff ℝ ∞ g →
      (∀ x ∉ B, g x = 0) → total μ r g ≤ C * orderNorm μ r g := by
  obtain ⟨C,hc,h⟩ := Jets.lower_norms μ (curry I) hB hb r
  refine ⟨C,hc,?_⟩
  intro g hg hk
  have he := h (lift hB.isClosed hg hk)
  simp_rw [← orderNorm_field μ hB,field_lift] at he
  exact he

end Coordinates
end HaefligerThurston.Factor
