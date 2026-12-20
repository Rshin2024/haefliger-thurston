import FactorRealAffineJet

/-!
# An integrated second Taylor remainder on each ordered jet

Differentiating f(s)+(1−s)f'(s) along the line segment replaces the
linear Taylor error by an integral with weight 1−s. The bound is uniform
in the jet order before multiplying by the two derivative norms.
-/

noncomputable section
namespace HaefligerThurston.Factor
open MeasureTheory Set Metric Coordinates
open scoped ContDiff

namespace Ray
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {f g h : ℝ → V}

theorem taylor_energy (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (hc : Continuous h) :
    ‖f 1 - f 0 - g 0‖^2 ≤ 4 * energy 0 h := by
  let q := fun s : ℝ => f s + (1-s) • g s - f 1
  let p := fun s : ℝ => (1-s) • h s
  have hp : Continuous p := by unfold p; fun_prop
  have hd (t : ℝ) : HasDerivAt q (p t) t := by
    have e := ((hf t).add (((hasDerivAt_id t).const_sub 1).smul (hg t))).sub_const (f 1)
    convert! e using 1
    simp only [id_eq,neg_smul,one_smul,p]
    abel
  have hz : q 1 = 0 := by simp [q]
  have h₀ : q 0 = -(f 1 - f 0 - g 0) := by simp only [q,sub_zero,one_smul]; abel
  have h₁ := initial hd hp hz
  rw [h₀,norm_neg] at h₁
  apply h₁.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [energy,mul_zero,pow_zero,one_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t ht
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [show p t = (1-t) • h t from rfl,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])

end Ray

namespace Coordinates
variable {I : Type} [Fintype I] [DecidableEq I]
  {f u : Space I → Space I} {R : ℝ}

lemma component_d (f : Space I → Space I) (k : ℕ) (x : Space I) :
    fderiv ℝ (components I f k) x = curry I k (components I f (k+1) x) := by
  rw [components,Function.comp_apply,curry_uncurry]

lemma component_d_bound (f : Space I → Space I) (k : ℕ) (x z : Space I) :
    ‖fderiv ℝ (components I f k) x z‖ ≤ ‖z‖ * ‖components I f (k+1) x‖ := by
  rw [component_d,mul_comm]
  apply ((curry I k _).le_opNorm z).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact ((curry I k).le_of_opNorm_le (curry_le I k) _).trans_eq (one_mul _)

def secondJump (f u : Space I → Space I) (k : ℕ) (x : Space I) :=
  ‖components I f k (x+u x) - components I f k x - fderiv ℝ (components I f k) x (u x)‖

lemma secondJump_continuous (hf : ContDiff ℝ ∞ f) (hu : Continuous u) (k : ℕ) :
    Continuous (secondJump f u k) := by
  have h := components_smooth hf k
  exact (((h.continuous.comp (continuous_id.add hu)).sub h.continuous).sub
    ((h.continuous_fderiv (by simp)).clm_apply hu)).norm

lemma secondJump_point (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : Space I) (hx : ‖u x‖ ≤ R) :
    secondJump f u k x ^ 2 ≤
      4*(R^2)^2 * ∫ t in (0:ℝ)..1, ‖components I f (k+2) (x+t • u x)‖^2 := by
  let z := u x
  let q := fun j (t : ℝ) => components I f j (x + t • z)
  let p := fun j (t : ℝ) => fderiv ℝ (components I f j) (x + t • z) z
  let E := (curry I k).flip z
  have hq (j : ℕ) : Continuous (q j) :=
    (components_smooth hf j).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hp (j : ℕ) : Continuous (p j) :=
    (((components_smooth hf j).continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).eval_const z
  have hd (j : ℕ) (t : ℝ) : HasDerivAt (q j) (p j t) t := by
    have hline : HasDerivAt (fun s : ℝ => x + s • z) z t := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const z).const_add x
    exact (((components_smooth hf j).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hline
  have he : p k = E ∘ q (k+1) := by
    funext t
    unfold p
    rw [component_d]
    rfl
  have hd' (t : ℝ) : HasDerivAt (p k) ((E ∘ p (k+1)) t) t := by
    rw [he]
    exact E.hasFDerivAt.comp_hasDerivAt t (hd (k+1) t)
  have ht := Ray.taylor_energy (hd k) hd' (E.continuous.comp (hp (k+1)))
  have hbound (t : ℝ) : ‖(E ∘ p (k+1)) t‖ ≤ R^2 * ‖q (k+2) t‖ := by
    have h₁ : ‖E (p (k+1) t)‖ ≤ ‖p (k+1) t‖ * ‖z‖ :=
      ((curry I k _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (((curry I k).le_of_opNorm_le (curry_le I k) _).trans_eq
          (one_mul _)) (norm_nonneg _))
    have h₂ : ‖p (k+1) t‖ ≤ ‖z‖ * ‖q (k+2) t‖ := component_d_bound f (k+1) _ _
    apply h₁.trans
    apply (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)).trans
    rw [mul_right_comm,← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx _) (norm_nonneg _)
  have h₁ := Ray.energy_mono 0 (E.continuous.comp (hp (k+1))) (hq (k+2)) hbound
  have h₂ := ht.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  simpa only [q,p,z,one_smul,zero_smul,add_zero,Ray.energy,mul_zero,pow_zero,one_mul,
    ← mul_assoc,secondJump] using h₂

variable (μ : Measure (Space I)) [μ.IsAddHaarMeasure]

lemma secondJump_size {B : Set (Space I)} (hB : IsCompact B)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hu : ContDiff ℝ ∞ u) (h₁ : ∀ x, ‖fderiv ℝ u x‖ ≤ 1/2)
    (hv : ∀ x ∈ B, ‖u x‖ ≤ R)
    (k : ℕ) (hz : ∀ x ∉ B, secondJump f u k x = 0) :
    size μ (secondJump f u k) ≤ segmentCost I * R^2 * orderNorm μ (k+2) f := by
  have hc : Continuous (fun x => ‖components I f (k+2) x‖^2) := by
    have := (components_smooth hf (k+2)).continuous
    fun_prop
  have hpc : Continuous (fun x => secondJump f u k x ^ 2) := by
    have := secondJump_continuous hf hu.continuous k
    fun_prop
  have hi := segment_integral μ hB hu h₁ hpc
    (fun x hx => by simp [hz x hx]) hc
    ((component_compact hk (k+2)).comp_left (g:=fun z => ‖z‖^2) (by simp))
    (fun _ => sq_nonneg _) (by positivity : 0 ≤ 4*(R^2)^2)
    (fun x hx => secondJump_point hf k x (hv x hx))
  rw [← order_sq] at hi
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (mul_nonneg segmentCost_nn (sq_nonneg _)) (order_nn ..),hi.trans ?_⟩
  unfold segmentCost
  conv => rhs; rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

end Coordinates
end HaefligerThurston.Factor
