import FactorTameFactors
import FactorErrorContinuity

/-!
# Uniform L² bound on the lower chain-rule remainder

Only primitive endpoint bounds on the outer and inner displacements
are required. The constant depends on the support regions, derivative
order, first-derivative bound and inverse Jacobian bound. The final
statement includes every ordered coordinate direction simultaneously.
-/

noncomputable section
namespace HaefligerThurston.Factor.Partitions
open GN Coordinates Set MeasureTheory Metric
open scoped ContDiff

variable {I : Type*} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {B K : Set (Space I)} {r : ℕ} {M J : ℝ}

lemma single_term (hB : IsCompact B) (hK : IsCompact K)
    (hr : 3 < r) (hM : 1 ≤ M) (hJ : 1 ≤ J) {c : OrderedFinpartition r}
    (hc : c ∈ middle (show 1 < r by omega)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {g u : Space I → Space I} {T : Space I ≃ₜ Space I} {A H : ℝ},
      Controls μ B K r M J A H g u T →
      ∀ v : Fin r → Space I, (∀ i, ‖v i‖ ≤ 1) →
      (∫ x, ‖term g T x v c‖^2 ∂μ) ≤ C*H^2 := by
  obtain ⟨D,hd,h⟩ := new_factors μ (M := M) (K := K) hB hr hJ hc
  let C := (M^c.length)^2 * (∏ i, D i) * (μ.real K + Fintype.card (Option (Active c)))
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (sq_nonneg _)
    (Finset.prod_nonneg fun i _ => hd i)) (by positivity)
  refine ⟨C,hC,?_⟩
  intro g u T A H hT v hv
  obtain ⟨hl,hu,ht,_⟩ := middle_budget hc
  have he := exponent_budget hr (order c) hl hu ht.le
  have hf (x : Space I) (i) : ‖fderiv ℝ T x (v i)‖ ≤ M :=
    ((fderiv ℝ T x).le_of_opNorm_le_of_le (hT.first x) (hv i)).trans_eq (mul_one _)
  apply product_bound hT.low hT.small hT.high
    (fun i => by unfold exponent; positivity) he hd (h hT v hv) hK
  · intro x hx
    rw [term_support hB.isClosed hT (by omega) c v _ hx,norm_zero]
  · intro x
    rw [abs_of_nonneg (norm_nonneg _)]
    exact term_le _ _ _ _ _ hM (hf x)

omit [DecidableEq I] in
lemma err_sum (hr : 1 < r) {g : Space I → Space I} {T : Space I ≃ₜ Space I}
    (hg : ContDiff ℝ ∞ g) (ht : ContDiff ℝ ∞ (⇑T)) (v : Fin r → Space I) (x : Space I) :
    err g T v x = ∑ c ∈ middle hr, term g T x v c := by
  rw [err,chain hr hg ht,add_sub_cancel_left]

theorem uniform_remainder (hB : IsCompact B) (hK : IsCompact K)
    (hr : 3 < r) (hM : 1 ≤ M) (hJ : 1 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {g u : Space I → Space I} {T : Space I ≃ₜ Space I} {A H : ℝ},
      Controls μ B K r M J A H g u T →
      ∀ v : Fin r → Space I, (∀ i, ‖v i‖ ≤ 1) →
      (∫ x, ‖err g T v x‖^2 ∂μ) ≤ C*H^2 := by
  classical
  have hr' : 1 < r := by omega
  let S := middle hr'
  choose! D hd h using fun c (hc : c ∈ S) => single_term μ hB hK hr hM hJ hc
  refine ⟨(S.card : ℝ) * ∑ c ∈ S, D c,
    mul_nonneg (by positivity) (Finset.sum_nonneg hd),?_⟩
  intro g u T A H hT v hv
  let F := fun (c : OrderedFinpartition r) x => ‖term g T x v c‖^2
  have hi (c : OrderedFinpartition r) : Integrable (F c) μ := by
    have hc := term_continuous hT.outer hT.trans v c
    apply Continuous.integrable_of_hasCompactSupport
    · unfold F; fun_prop
    · apply HasCompactSupport.intro hK
      intro x hx
      simp only [F,term_support hB.isClosed hT (by omega) c v x hx,norm_zero]
      norm_num
  have hs (x : Space I) : ‖err g T v x‖^2 ≤ (S.card:ℝ) * ∑ c ∈ S, F c x := by
    rw [err_sum hr' hT.outer hT.trans]
    have hb := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ))
      (fun c => ‖term g T x v c‖)
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hb
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans hb
  have hmain := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => sq_nonneg ‖err g T v x‖)
    ((integrable_finsetSum S (fun i _ => hi i)).const_mul (S.card:ℝ))
    (Filter.Eventually.of_forall hs)
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)] at hmain
  rw [mul_assoc,Finset.sum_mul]
  exact hmain.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun c hc => h c hc hT v hv) (by positivity))

def errorArray (g : Space I → Space I) (T : Space I ≃ₜ Space I) (r : ℕ) (x : Space I) :
    Level I r := WithLp.toLp 2 (fun t => err g T (axes t) x)

theorem array_remainder (hB : IsCompact B) (hK : IsCompact K)
    (hr : 3 < r) (hM : 1 ≤ M) (hJ : 1 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {g u : Space I → Space I} {T : Space I ≃ₜ Space I} {A H : ℝ},
      Controls μ B K r M J A H g u T →
      (∫ x, ‖errorArray g T r x‖^2 ∂μ) ≤ C*H^2 := by
  obtain ⟨D,hd,h⟩ := uniform_remainder μ hB hK hr hM hJ
  refine ⟨Fintype.card (Fin r → I) * D,by positivity,?_⟩
  intro g u T A H hT
  have hv (t : Fin r → I) (i) : ‖axes t i‖ ≤ 1 := by
    rw [axes,axis,← EuclideanSpace.basisFun_apply]
    exact (OrthonormalBasis.norm_eq_one ..).le
  let F := fun (t : Fin r → I) x => ‖err g T (axes t) x‖^2
  have hi (t : Fin r → I) : Integrable (F t) μ := by
    have hc := chain_continuous hT.trans hT.outer (axes t)
    apply Continuous.integrable_of_hasCompactSupport
    · unfold F; fun_prop
    · apply HasCompactSupport.intro hK
      intro x hx
      have hz : err g T (axes t) x = 0 := by
        rw [err_sum (by omega : 1 < r) hT.outer hT.trans]
        exact Finset.sum_eq_zero fun c _ => term_support hB.isClosed hT (by omega) c _ x hx
      simp [F,hz]
  have he (x : Space I) : ‖errorArray g T r x‖^2 = ∑ t, F t x :=
    PiLp.norm_sq_eq_of_L2 _ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply (Finset.sum_le_sum (fun t _ => h hT (axes t) (hv t))).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

end HaefligerThurston.Factor.Partitions
