import ThinArrayLocal
import ThinArrayScaling
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth cutoffs with controlled derivative costs

An arbitrary compactly supported smooth scalar cutoff may be pulled
back by linear maps of at most exponential cost. Products, sums and
differences preserve these costs in every fixed order.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter Real
open scoped ContDiff

variable {I E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a : Weight I} {w : Witness a}
  {c d : I → E → ℝ}

lemma compact_size {u : E → F} (hf : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ Size u n C := by
  choose b hb using fun k : Fin (n+1) =>
    (hk.iteratedFDeriv (𝕜:=ℝ) k.val).exists_bound_of_continuous
      (hf.continuous_iteratedFDeriv (by simp))
  obtain ⟨C,hC⟩ := (Set.finite_range b).exists_le
  refine ⟨C,(norm_nonneg _).trans ((hb 0 0).trans (hC _ ⟨0,rfl⟩)),?_⟩
  intro z k h
  let i : Fin (n+1) := ⟨k,by omega⟩
  exact (hb i z).trans (hC _ ⟨i,rfl⟩)

lemma CostField.linear {φ : F → ℝ} (hf : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (L : I → E →L[ℝ] F) (h : Moderate w.val (fun i => ‖L i‖)) :
    CostField w (fun i => φ ∘ L i) := by
  refine ⟨fun i => hf.comp (L i).contDiff,?_⟩
  intro n
  obtain ⟨C,hC,hb⟩ := compact_size hf hk n
  refine ⟨_,(Moderate.const w.val hC).mul ((h.add_one w.nonneg).pow n),?_⟩
  intro i z k hkn
  rw [(L i).iteratedFDeriv_comp_right hf z (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul (hb _ _ hkn)
    ((pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (norm_nonneg _)) hkn))
    (by positivity) hC

lemma CostField.add (h : CostField w c) (k : CostField w d) :
    CostField w (fun i => c i + d i) := by
  refine ⟨fun _ => (h.smooth _).add (k.smooth _),?_⟩
  intro n
  obtain ⟨b,hb,he⟩ := h.norm n
  obtain ⟨f,hf,hk⟩ := k.norm n
  have b₁ : Assembly.Rates.Cost w.val b := hb.2
  have b₂ : Assembly.Rates.Cost w.val f := hf.2
  exact ⟨fun i => b i + f i,⟨fun i => add_nonneg (hb.1 i) (hf.1 i),b₁.add b₂ w.nonneg⟩,
    fun i x => At.add (h.smooth _) (k.smooth _) (he i x) (hk i x)⟩

lemma CostField.neg (h : CostField w c) : CostField w (fun i => - c i) := by
  refine ⟨fun _ => (h.smooth _).neg,?_⟩
  intro n
  obtain ⟨b,hb,he⟩ := h.norm n
  refine ⟨_,hb,?_⟩
  intro i x k hkn
  rw [iteratedFDeriv_neg_apply,norm_neg]
  exact he i x k hkn

lemma CostField.mul (h : CostField w c) (k : CostField w d) :
    CostField w (fun i => c i * d i) := by
  refine ⟨fun _ => (h.smooth _).mul (k.smooth _),?_⟩
  intro n
  obtain ⟨b,hb,he⟩ := h.norm n
  obtain ⟨f,hf,hk⟩ := k.norm n
  refine ⟨_,(Moderate.const w.val (show 0 ≤ (2:ℝ)^n by positivity)).mul (hb.mul hf),?_⟩
  intro i x j hj
  change ‖iteratedFDeriv ℝ j (fun z => c i z * d i z) x‖ ≤ _
  apply (norm_iteratedFDeriv_mul_le (h.smooth i) (k.smooth i) x (n:=j) (by simp)).trans
  have ha := hb.1 i
  have hd := hf.1 i
  calc
    _ ≤ ∑ l ∈ Finset.range (j+1), (j.choose l:ℝ)*b i*f i := by
      apply Finset.sum_le_sum
      intro l hl
      have e := Finset.mem_range.mp hl
      exact mul_le_mul (mul_le_mul_of_nonneg_left (he i x _ (by omega)) (by positivity))
        (hk i x _ (by omega)) (norm_nonneg _) (by positivity)
    _ = (2:ℝ)^j * (b i*f i) := by
      have eq : (∑ l ∈ Finset.range (j+1), (j.choose l:ℝ)) = 2^j := by
        exact_mod_cast Nat.sum_range_choose j
      rw [← Finset.sum_mul,← Finset.sum_mul,eq,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj)
      (mul_nonneg ha hd)

end HaefligerThurston.ThinArray
