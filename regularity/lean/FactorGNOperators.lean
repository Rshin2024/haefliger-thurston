import FactorGNTensors
import FactorSharp

/-!
# Interpolation majorants for operator norms and their pullbacks

The Euclidean ordered tensor norm dominates the continuous multilinear
operator norm. Pullback by a homeomorphism with a differentiable inverse
costs only a fixed Jacobian bound in the majorant.
-/

noncomputable section
namespace HaefligerThurston.Factor
open MeasureTheory Set Real
open scoped ContDiff

namespace GN
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X} {A H θ C : ℝ} {u v : X → ℝ}

lemma Majorizes.mono (h : Majorizes μ A H θ C u)
    (hv : ∀ x, 0 ≤ v x) (hle : ∀ x, v x ≤ u x) : Majorizes μ A H θ C v := by
  obtain ⟨G,hc,hk,hn,hi,hg⟩ := h
  exact ⟨G,hc,hk,hn,hi,fun x => (pow_le_pow_left₀ (hv x) (hle x) 2).trans (hg x)⟩

section Pullback
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [ν.IsAddHaarMeasure]

lemma Majorizes.pull {w : Y → ℝ} (h : Majorizes ν A H θ C w)
    (hC : 0 ≤ C) (hθ' : θ ≤ 1)
    (T : Y ≃ₜ Y) (T' : Y → Y →L[ℝ] Y) (hd : ∀ x, HasFDerivAt T.symm (T' x) x)
    {J : ℝ} (hJ : 1 ≤ J) (hj : ∀ x, |(T' x).det| ≤ J) :
    Majorizes ν A H θ (C * J) (w ∘ T) := by
  obtain ⟨G,hc,hk,hn,hi,hg⟩ := h
  have hp := zero_lt_one.trans_le hJ
  have ht : HasCompactSupport (fun x => G (T x) / J) :=
    (hk.comp_homeomorph T).comp_left (g := fun y => y/J) (by simp)
  refine ⟨fun x => G (T x) / J, (hc.comp T.continuous).div_const _,ht,
    fun x => div_nonneg (hn _) hp.le,?_,?_⟩
  · rw [integral_div,div_le_iff₀ hp,mul_comm (H^2)]
    exact (pullback_bound ν T T' hd hj hc hk hn).trans (mul_le_mul_of_nonneg_left hi hp.le)
  · intro x
    apply (hg (T x)).trans
    have he : G (T x)^θ = J^θ * (G (T x) / J)^θ := by
      rw [← mul_rpow hp.le (div_nonneg (hn _) hp.le),mul_div_cancel₀ _ hp.ne']
    rw [he]
    have hj' := (rpow_le_rpow_of_exponent_le hJ hθ').trans_eq (rpow_one _)
    have h1 : 0 ≤ (G (T x)/J)^θ := rpow_nonneg (div_nonneg (hn _) hp.le) _
    have h2 : 0 ≤ C * (A^2)^(1-θ) := mul_nonneg hC (rpow_nonneg (sq_nonneg _) _)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj' h1) h2).trans_eq (by ring)

end Pullback
end GN

namespace Coordinates
variable {I : Type*} [Fintype I] [DecidableEq I]

lemma curry_array {r : ℕ} (A : Space I [×(r+1)]→L[ℝ] Space I) :
    (arrayOp I r).comp A.curryLeft = curry I r (arrayOp I (r+1) A) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [← axis_sum x, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,curry_axis]
  congr 1
  apply PiLp.ext
  intro t
  change A.curryLeft (axis I i) (axes t) = A (axes (Fin.cons (α := fun _ => I) i t))
  rw [ContinuousMultilinearMap.curryLeft_apply,axes_cons]

lemma operator_le (r : ℕ) (A : Space I [×r]→L[ℝ] Space I) : ‖A‖ ≤ ‖arrayOp I r A‖ := by
  induction r with
  | zero =>
    apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
    intro t
    have h : t = axes (I := I) (Fin.elim0 : Fin 0 → I) := Subsingleton.elim _ _
    rw [h]
    simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one]
    exact PiLp.norm_apply_le (arrayOp I 0 A) Fin.elim0
  | succ r ih =>
    rw [← A.curryLeft_norm]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    apply (ih (A.curryLeft x)).trans
    rw [← ContinuousLinearMap.comp_apply, curry_array]
    apply ((curry I r _).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact ((curry I r).le_of_opNorm_le (curry_le I r) _).trans_eq (one_mul _)

variable (μ : Measure (Space I)) [μ.IsAddHaarMeasure]

theorem operator_interpolation {B : Set (Space I)} (hB : IsCompact B)
    (k : ℕ) {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A H : ℝ), 0 < A → 0 < H →
      ∀ f : Space I → Space I, ContDiff ℝ ∞ f → (∀ x ∉ B, f x = 0) →
      (∀ x, ‖components I f k x‖ ≤ A) → orderNorm μ (k+m) f ≤ H →
      GN.Majorizes μ A H ((j:ℝ)/m) C (fun x => ‖iteratedFDeriv ℝ (k+j) f x‖) := by
  obtain ⟨C,hc,h⟩ := Jets.tensor_interpolation μ (ordered I) hB k hm hj
  refine ⟨C,hc,?_⟩
  intro A H ha hh f hf hk hl hu
  let p := lift hB.isClosed hf hk
  have he : field p = f := field_lift _ _ _
  have h0 := orderNorm_field μ hB p (k+m)
  rw [he] at h0
  have h1 : ∀ x, ‖p.val k x‖ ≤ A := fun x => hl x
  apply (h A H ha hh p h1 (h0.symm.le.trans hu)).mono (fun _ => norm_nonneg _)
  intro x
  change ‖iteratedFDeriv ℝ (k+j) f x‖ ≤ ‖components I f (k+j) x‖
  rw [components_eq hf]
  exact operator_le _ _

end Coordinates
end HaefligerThurston.Factor
