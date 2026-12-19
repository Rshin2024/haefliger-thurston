import FactorRealAvailable

/-!
# A retained low factor in every middle chain term

The index set has at least two displacement factors. Keeping one
power of the low bound before integrating the product gives the
quadratic estimate needed for the composition difference.
-/

noncomputable section
namespace HaefligerThurston.Factor.GN
open Real MeasureTheory Set

variable {J : Type*} [Fintype J] {A H : ℝ}

lemma product_gain_point (hcard : 2 ≤ Fintype.card J) {θ C G u : J → ℝ} (ha : 0 < A) (ha' : A ≤ 1) (hh : A ≤ H)
    (hθ : ∀ i, 0 ≤ θ i) (hs : ∑ i, θ i ≤ 1)
    (hc : ∀ i, 0 ≤ C i) (hg : ∀ i, 0 ≤ G i)
    (hu : ∀ i, u i ^ 2 ≤ C i * (A^2)^(1-θ i) * G i ^ θ i) :
    (∏ i, u i)^2 ≤ (∏ i, C i) * (A^2 * (H^2 + ∑ i, G i)) := by
  let M := H^2 + ∑ i, G i
  have hm : A^2 ≤ M := (pow_le_pow_left₀ ha.le hh 2).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hg i))
  have hm' : 0 < M := (by positivity : 0 < A^2).trans_le hm
  have hM (i) : G i ≤ M :=
    (Finset.single_le_sum (f := G) (fun i _ => hg i) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  have hprod : (∏ i, G i ^ θ i) ≤ M ^ ∑ i, θ i := by
    rw [rpow_sum_of_pos hm']
    exact Finset.prod_le_prod (fun i _ => rpow_nonneg (hg i) _)
      (fun i _ => rpow_le_rpow (hg i) (hM i) (hθ i))
  have hb : (∏ i, (A^2)^(1-θ i)) ≤ A^2 * M ^ (1-∑ i, θ i) := by
    have hA : 0 < A^2 := by positivity
    rw [← rpow_sum_of_pos hA, Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one]
    have hc' : (2:ℝ) ≤ Fintype.card J := by exact_mod_cast hcard
    calc
      _ ≤ (A^2) ^ ((1:ℝ)+(1-∑ i, θ i)) :=
        rpow_le_rpow_of_exponent_ge hA (pow_le_one₀ ha.le ha') (by linarith)
      _ = A^2 * (A^2) ^ ((1:ℝ)-∑ i, θ i) := by rw [rpow_add hA,rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow hA.le hm (sub_nonneg.mpr hs)) hA.le
  rw [← Finset.prod_pow]
  apply (Finset.prod_le_prod (fun _ _ => sq_nonneg _) (fun i _ => hu i)).trans
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => hc i)
  apply (mul_le_mul hb hprod (Finset.prod_nonneg fun i _ => rpow_nonneg (hg i) _)
    (mul_nonneg (sq_nonneg _) (rpow_nonneg hm'.le _))).trans_eq
  rw [mul_assoc,← rpow_add hm',sub_add_cancel,rpow_one]

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

theorem product_gain (hcard : 2 ≤ Fintype.card J) {θ C : J → ℝ} (ha : 0 < A) (ha' : A ≤ 1) (hh : A ≤ H)
    (hθ : ∀ i, 0 ≤ θ i) (hs : ∑ i, θ i ≤ 1) (hc : ∀ i, 0 ≤ C i)
    {u : J → X → ℝ} (hu : ∀ i, Majorizes μ A H (θ i) (C i) (u i))
    {K : Set X} (hk : IsCompact K) {w : X → ℝ} (hw : ∀ x ∉ K, w x = 0)
    {L : ℝ} (hbound : ∀ x, |w x| ≤ L * ∏ i, u i x) :
    (∫ x, w x ^ 2 ∂μ) ≤
      L^2 * (∏ i, C i) * (μ.real K + Fintype.card J) * (A*H)^2 := by
  choose G hcg hkg hng hi hg using hu
  have hG (i : J) := (hcg i).integrable_of_hasCompactSupport (μ := μ) (hkg i)
  have hsum : (∫ x in K, ∑ i, G i x ∂μ) ≤ Fintype.card J * H^2 := by
    rw [integral_finsetSum _ (fun i _ => (hG i).integrableOn)]
    apply le_trans (Finset.sum_le_sum (fun i _ =>
      (setIntegral_le_integral (s := K) (hG i) (Filter.Eventually.of_forall (hng i))).trans (hi i)))
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hint : IntegrableOn (fun x => ∑ i, G i x) K μ :=
    (integrable_finsetSum _ (fun i _ => hG i)).integrableOn
  have hconst : IntegrableOn (fun _ => H^2) K μ := integrableOn_const hk.measure_lt_top.ne
  have htot : (∫ x in K, H^2 + ∑ i, G i x ∂μ) ≤ (μ.real K + Fintype.card J)*H^2 := by
    rw [integral_add hconst hint,setIntegral_const,smul_eq_mul,add_mul]
    exact add_le_add le_rfl hsum
  have hzero (x : X) (hx : x ∉ K) : w x ^ 2 = 0 := by rw [hw x hx]; norm_num
  have hc₀ := Finset.prod_nonneg (s := Finset.univ) (fun i _ => hc i)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hh' := mul_le_mul_of_nonneg_left htot
    (mul_nonneg (mul_nonneg (sq_nonneg L) hc₀) (sq_nonneg A))
  apply le_trans _ (hh'.trans_eq (by ring))
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((hconst.add hint).const_mul _)
  apply Filter.Eventually.of_forall
  intro x
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hbound x) 2
  rw [sq_abs,mul_pow] at h1
  have h2 := product_gain_point hcard ha ha' hh hθ hs hc
    (fun i => hng i x) (fun i => hg i x)
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by simp only [Pi.add_apply]; ring))

end HaefligerThurston.Factor.GN
