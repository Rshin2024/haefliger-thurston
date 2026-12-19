import FactorFields

/-!
# Frequency separation stated for smooth Euclidean vector fields

There are no analytic estimates as assumptions. The seminorm orderNorm
uses all ordered components of the k-fold derivative in the ℓ² tensor norm.
-/

noncomputable section
namespace HaefligerThurston.Factor.Coordinates
open Jets Set Metric MeasureTheory
open scoped ContDiff

variable (I : Type*) [Fintype I] [DecidableEq I]

lemma curry_le (k : ℕ) : ‖curry I k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖∑ i, x i • slice I k z i‖ ≤ _
  apply (norm_sum_le ..).trans
  simp_rw [norm_smul, ← curry_axis]
  apply (Real.sum_mul_le_sqrt_mul_sqrt ..).trans_eq
  rw [ordered I k z, ← EuclideanSpace.norm_sq_eq x, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _),mul_comm]

variable {I}

lemma components_sub {f g : Space I → Space I}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    components I (f-g) k = components I f k - components I g k := by
  induction k with
  | zero => funext x; simp [components]
  | succ k ih =>
    funext x
    have he := (((components_smooth hf k).differentiable (by simp) x).hasFDerivAt.sub
      ((components_smooth hg k).differentiable (by simp) x).hasFDerivAt).fderiv
    simp only [components, ih, Function.comp_apply, Pi.sub_apply, he, map_sub]

variable (μ : Measure (Space I)) [μ.IsAddHaarMeasure]

def orderNorm (k : ℕ) (f : Space I → Space I) :=
  Real.sqrt (∫ x, ‖components I f k x‖^2 ∂μ)

lemma orderNorm_field {B : Set (Space I)} (hB : IsCompact B)
    (h : sections (curry I) B) (k : ℕ) :
    orderNorm μ k (field h) = homogeneous μ hB k h := by
  rw [orderNorm, recover_components, homogeneous_eq]

theorem frequency_separation :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
    ∀ N : ℝ, 0 < N → ∀ f : Space I → Space I, ContDiff ℝ ∞ f →
      (∀ x, 1 < ‖x‖ → f x = 0) →
      ∃ p : Space I → Space I, ContDiff ℝ ∞ p ∧
        (∀ x, 1+1/N < ‖x‖ → p x = 0) ∧ ∀ k,
          orderNorm μ k (f-p) ≤ orderNorm μ k f ∧
          orderNorm μ k (f-p) ≤ 2/N * orderNorm μ (k+1) f ∧
          ∀ j, orderNorm μ (k+j) p ≤ C j * N^j * orderNorm μ k f := by
  have hB := isCompact_closedBall (0:Space I) 1
  obtain ⟨C,hC,hsep⟩ := homogeneous_separation μ (ordered I) hB subset_rfl
  refine ⟨C,hC,?_⟩
  intro N hn f hf hs
  have hs' : ∀ x ∉ closedBall (0:Space I) 1, f x = 0 := by
    intro x hx
    rw [mem_closedBall, dist_zero_right,not_le] at hx
    exact hs x hx
  let h := lift hB.isClosed hf hs'
  have hread : field h = f := field_lift _ _ _
  have hnorm (k : ℕ) : orderNorm μ k f = homogeneous μ hB k h := by
    rw [← hread, orderNorm_field μ hB]
  obtain ⟨p,_,hp⟩ := hsep N hn h
  refine ⟨field p, field_smooth p, ?_, ?_⟩
  · intro x hx
    exact field_supported p x (by rwa [mem_closedBall,dist_zero_right,not_le])
  intro k
  obtain ⟨hcut,hgain,hhigh⟩ := hp k
  have he : orderNorm μ k (f - field p) =
      Real.sqrt (∫ x, ‖h.val k x - p.val k x‖^2 ∂μ) := by
    rw [orderNorm, components_sub hf (field_smooth p), ← hread, recover_components,
      recover_components]
    rfl
  rw [he, hnorm k, hnorm (k+1)]
  refine ⟨Real.sqrt_le_iff.mpr ⟨apply_nonneg _ _, hcut⟩, hgain.trans ?_, ?_⟩
  · have hh := apply_nonneg (homogeneous μ (D := curry I) hB (k+1)) h
    have hle : 2 * ‖curry I k‖ ≤ 2 := mul_le_of_le_one_right (by norm_num) (curry_le I k)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hn.le) hh
  · intro j
    rw [orderNorm_field μ (isCompact_closedBall _ _)]
    exact hhigh j

end HaefligerThurston.Factor.Coordinates
