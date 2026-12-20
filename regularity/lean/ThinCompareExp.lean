import ThinCompareWeight

/-!
# Joint derivatives along an exponentially contracting passive path
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Comparison
open Rapid Filter Set Metric Real
open scoped ContDiff

variable {I E F P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a : Weight I} {U : I → Set E} {c : I → E → ℝ} {f : I → E → F}

lemma at_bounds (h : Jets a.val U f) {b : I → ℝ} (hb : Moderate a.val b)
    (he : ∀ i, ∀ x ∈ U i, ‖f i x‖ ≤ b i) (n : ℕ) :
    ∃ d : I → ℝ, Moderate a.val d ∧ ∀ i, ∀ x ∈ U i, At (f i) n x (d i) := by
  obtain ⟨d,hd,hf⟩ := h.bound n
  refine ⟨_,moderate_add hb hd (fun i => (a.positive i).le),?_⟩
  rintro i x hx (_|j) hj
  · rw [norm_iteratedFDeriv_zero]
    exact (he _ _ hx).trans (le_add_of_nonneg_right (hd.1 i))
  exact (hf _ _ hx j (by omega)).trans (le_add_of_nonneg_left (hb.1 i))

lemma smul_jets (h : Jets a.val U c) (k : Jets a.val U f) {r s : I → ℝ}
    (hr : Moderate a.val r) (hs : Moderate a.val s)
    (hc : ∀ i, ∀ x ∈ U i, ‖c i x‖ ≤ r i) (hf : ∀ i, ∀ x ∈ U i, ‖f i x‖ ≤ s i) :
    Jets a.val U (fun i x => c i x • f i x) := by
  refine ⟨fun i => (h.smooth i).smul (k.smooth i),?_⟩
  intro n
  obtain ⟨b,hb,h₁⟩ := at_bounds h hr hc (n+1)
  obtain ⟨d,hd,h₂⟩ := at_bounds k hs hf (n+1)
  refine ⟨_,(Moderate.const _ (show 0 ≤ (2:ℝ)^(n+1) by positivity)).mul (hb.mul hd),?_⟩
  intro i x hx j hj
  apply (norm_iteratedFDeriv_smul_le (h.smooth i) (k.smooth i) x (n:=j+1) (by simp)).trans
  have ha := hb.1 i
  have he := hd.1 i
  calc
    _ ≤ ∑ l ∈ Finset.range (j+1+1), ((j+1).choose l:ℝ)*b i*d i := by
      apply Finset.sum_le_sum
      intro l hl
      have hm := Finset.mem_range.mp hl
      exact mul_le_mul (mul_le_mul_of_nonneg_left (h₁ i x hx _ (by omega)) (by positivity))
        (h₂ i x hx _ (by omega)) (norm_nonneg _) (by positivity)
    _ = (2:ℝ)^(j+1) * (b i*d i) := by
      have eq : (∑ l ∈ Finset.range (j+1+1), ((j+1).choose l:ℝ)) = 2^(j+1) := by
        exact_mod_cast Nat.sum_range_choose (j+1)
      rw [← Finset.sum_mul,← Finset.sum_mul,eq,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_succ hj)) (mul_nonneg ha he)

lemma exp_cost (a : Weight I) : Moderate a.val (fun i => exp (a.val i)) :=
  ⟨fun _ => (exp_pos _).le,1,1,zero_le_one,zero_le_one,fun _ => by simp⟩

lemma exp_jets (a : Weight I) :
    Jets a.val (fun i => Iic (a.val i)) (fun _ => exp) := by
  refine ⟨fun _ => contDiff_exp,fun _ => ⟨_,exp_cost a,?_⟩⟩
  intro i x hx j _
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_eq_iterate,iter_deriv_exp,
    Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr hx

lemma path_jets (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] {r : I → ℝ}
    (hr : ∀ i, |r i| ≤ a.val i) {R : ℝ} (hR : 0 ≤ R) :
    Jets a.val (fun _ => Icc (0:ℝ) 1 ×ˢ closedBall (0:P) R)
      (fun i z => exp (r i * z.1) • z.2) := by
  let U : I → Set (ℝ × P) := fun _ => Icc (0:ℝ) 1 ×ˢ closedBall (0:P) R
  have hm : Moderate a.val (fun i => |r i|) :=
    moderate_smaller (exp_cost a) (fun _ => abs_nonneg _) (fun i => (hr i).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  have ht (i) (x : ℝ × P) (hx : x ∈ U i) : r i*x.1 ≤ a.val i :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hr i)) hx.1.1).trans
      (mul_le_of_le_one_right (a.positive i).le hx.1.2)
  have h₀ : Jets a.val U (fun i x => exp (r i*x.1)) :=
    (exp_jets a).comp ((Jets.linear _ U (ContinuousLinearMap.fst ℝ ℝ P)).scale (r:=r) hm)
      (fun i => (a.positive i).le) ht
  exact smul_jets h₀ (Jets.linear _ U (ContinuousLinearMap.snd ℝ ℝ P))
    (exp_cost a) (Moderate.const _ hR)
    (fun i x hx => by rw [Real.norm_of_nonneg (exp_pos _).le];exact exp_le_exp.mpr (ht i x hx))
    (fun _ _ hx => mem_closedBall_zero_iff.mp hx.2)

end HaefligerThurston.ThinArray.Internal.Comparison
