import PrefixSobolev
/-!
# A Sobolev embedding sufficient for torus transport

The loss s+n+1 comes from absolute summation. We convert complex scalar
components of a real displacement to the Fréchet operator norm of the
vector map explicitly.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase
open MeasureTheory Smooth Evaluation Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d s r : ℕ}
    {f : Space ι → ℂ} {F : Space ι → Space ι}

namespace Blend

lemma unit_bound (hf : Continuous f) (d : ℕ) (hr : r ≤ s) (x : Space ι) :
    ‖iteratedFDeriv ℝ r ((cutoff ι zero_le_one).truncate f) x‖ ≤
      6^Fintype.card ι * (Hnorm d f * (4*Real.pi)^s) := by
  let P := cutoff ι zero_le_one
  let U := fun (m : ι → ℤ) y => (P.χ m * coeff f m) * char (freq m) y
  have h (m : ι → ℤ) : ContDiff ℝ ∞ (U m) := contDiff_const.mul (char_smooth _)
  have hd := Hnorm_nn d f
  have he (m) : ‖iteratedFDeriv ℝ r (U m) x‖ ≤ Hnorm d f * (4*Real.pi)^s := by
    apply (term_bound (freq m) x r (P.χ m * coeff f m)).trans
    rw [norm_mul]
    change ‖(↑(fraction 1 m):ℂ)‖ * _ * _ ≤ _
    obtain ⟨ha,hb⟩ := fraction_bounds zero_le_one m
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    by_cases hm : 2*1 < ‖freq m‖
    · rw [off m hm,zero_mul,zero_mul];positivity
    · have hc : 2*Real.pi*‖freq m‖ ≤ 4*Real.pi := by
        nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (le_of_not_gt hm))]
      apply mul_le_mul _ ((pow_le_pow_left₀ (by positivity) hc r).trans
        (pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) hr)) (by positivity) hd
      exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans
        ((coeff_zero_bound hf m).trans (squareAt_le (Nat.zero_le _) f))
  change ‖iteratedFDeriv ℝ r (fun y => ∑ m ∈ box ι (2*1), U m y) x‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (f:=U)
    (fun m _ => ((h m).of_le (by simp)).contDiffAt)]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ _ (fun m _ => he m)).trans
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [show (3:ℝ)*(2*1) = 6 by norm_num] using
    count_box ι (show (1:ℝ) ≤ 2*1 by norm_num)

end Blend

def embeddingCost (ι : Type) [Fintype ι] (s : ℕ) :=
  (2+(4*Real.pi)^s)*6^Fintype.card ι

lemma embedding_nn (ι : Type) [Fintype ι] (s : ℕ) : 0 ≤ embeddingCost ι s := by
  unfold embeddingCost;positivity

theorem embedding (hf : ContDiff ℝ ∞ f) (hp : Periodic (standard ι) f)
    (hd : s+Fintype.card ι < d) (hr : r ≤ s) (x : Space ι) :
    ‖iteratedFDeriv ℝ r f x‖ ≤ embeddingCost ι s * Hnorm d f := by
  let P := Blend.cutoff ι zero_le_one
  have hs := ordinary_tail P hf hp le_rfl hd x hr
  rw [inv_one,one_pow,mul_one,iteratedFDeriv_sub_apply
    (hf.of_le (by simp)).contDiffAt ((P.smooth f).of_le (by simp)).contDiffAt] at hs
  apply (norm_le_norm_sub_add (iteratedFDeriv ℝ r f x) (iteratedFDeriv ℝ r (P.truncate f) x)).trans
  apply (add_le_add hs (Blend.unit_bound hf.continuous d hr x)).trans
  exact le_of_eq (by unfold embeddingCost;ring)

def cproj (i : ι) : Space ι →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜:=ℝ) i)

omit [Fintype ι] [DecidableEq ι] in
lemma cproj_norm (i : ι) (x : Space ι) : ‖cproj i x‖ = ‖x i‖ := Complex.norm_real _

omit [DecidableEq ι] in
lemma Hnorm_cproj (hf : ContDiff ℝ ∞ F) (d : ℕ) (i : ι) :
    Hnorm d (cproj i ∘ F) ≤ Hnorm d F := by
  have h : ‖cproj i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x;rw [cproj_norm,one_mul];exact PiLp.norm_apply_le x i
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum;intro k _
  apply squareAt_mono hf;intro x
  exact ((cproj i).norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp)).trans
    (mul_le_of_le_one_left (norm_nonneg _) h)

theorem embedding_vector (hf : ContDiff ℝ ∞ F) (hp : Periodic (standard ι) F)
    (hd : s+Fintype.card ι < d) :
    Frechet s (Fintype.card ι * embeddingCost ι s * Hnorm d F) F := by
  have ha := Hnorm_nn d F
  have hb := embedding_nn ι s
  intro x r hr
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  rw [mul_assoc (Fintype.card ι:ℝ),mul_assoc (Fintype.card ι:ℝ)]
  apply vector_norm;intro i
  have he := (cproj i).iteratedFDeriv_comp_left hf.contDiffAt
    (show (r:WithTop ℕ∞) ≤ ∞ by simp) (x:=x)
  have hh := (iteratedFDeriv ℝ r (cproj i ∘ F) x).le_opNorm u
  rw [he] at hh
  rw [←cproj_norm i]
  apply hh.trans
  rw [←he]
  have hp' : Periodic (standard ι) (cproj i ∘ F) := fun v y => congrArg (cproj i) (hp v y)
  exact mul_le_mul_of_nonneg_right
    ((embedding ((cproj i).contDiff.comp hf) hp' hd hr x).trans
      (mul_le_mul_of_nonneg_left (Hnorm_cproj hf d i) hb)) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

end HaefligerThurston.Prefix.Phase
