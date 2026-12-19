import ThinArrayCost
import ThinArrayParam
import AffinePlotBlend

/-!
# Joint derivative estimates for plots and affine restrictions

Rapid fields are required to have global fixed-order estimates. These
are preserved by parameter translations, linear substitution, linear
output maps and multiplication by a fixed smooth parameter function
cut off outside a compact neighborhood of the simplex.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter Metric AffinePlot
open scoped ContDiff

variable {I X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : Weight I} {w : Witness a} {u : I → E → F}

lemma Field.pre (h : Field w u) (L : X →L[ℝ] E) : Field w (fun i => u i ∘ L) := by
  refine ⟨fun i => (h.smooth i).comp L.contDiff,?_⟩
  intro n
  obtain ⟨b,hb,he⟩ := h.norm n
  refine ⟨_,rate_scale (show 0 ≤ (‖L‖+1)^n by positivity) hb,?_⟩
  intro i x k hk
  rw [L.iteratedFDeriv_comp_right (h.smooth i) x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm _ (b i)]
  exact mul_le_mul (he i _ k hk)
    ((pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (norm_nonneg _)) hk))
    (by positivity) (he i 0).nonneg

lemma Field.post (h : Field w u) (L : F →L[ℝ] X) : Field w (fun i => L ∘ u i) := by
  refine ⟨fun i => L.contDiff.comp (h.smooth i),?_⟩
  intro n
  obtain ⟨b,hb,he⟩ := h.norm n
  refine ⟨_,rate_scale (norm_nonneg L) hb,?_⟩
  intro i x k hk
  exact (L.norm_iteratedFDeriv_comp_left (h.smooth i).contDiffAt (by simp)).trans
    (mul_le_mul_of_nonneg_left (he i x k hk) (norm_nonneg _))

lemma Field.translate (h : Field w u) (x : I → E) :
    Field w (fun i y => u i (x i+y)) := by
  refine ⟨fun i => (h.smooth i).comp (contDiff_const.add contDiff_id),?_⟩
  intro n
  obtain ⟨b,hb,he⟩ := h.norm n
  refine ⟨_,hb,?_⟩
  intro i y k hk
  rw [iteratedFDeriv_comp_add_left]
  exact he i _ k hk

lemma Field.slice {v : I → X × E → F} (h : Field w v) (x : I → X) :
    Field w (fun i y => v i (x i,y)) := by
  have he := (h.translate (fun i => (x i,(0:E)))).pre (ContinuousLinearMap.inr ℝ X E)
  simpa only [Function.comp_def,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using he

lemma Field.zero (w : Witness a) : Field w (fun _ => (0:E → F)) :=
  ⟨fun _ => contDiff_const,fun n => ⟨_,zero_rate _,fun _ _ =>
    vanished (Eventually.of_forall (fun _ => rfl)) n⟩⟩

lemma Field.sum {J : Type} (s : Finset J) (f : J → I → E → F) (h : ∀ j ∈ s, Field w (f j)) :
    Field w (fun i => ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Field.zero _
  | @insert j s he ih =>
    simp only [Finset.sum_insert he]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih (fun _ hx => h _ (Finset.mem_insert_of_mem hx)))

lemma Field.right {v : I → X × E → E} (h : Field w v) {g : I → Diff E}
    (hg : Decays w.val g) :
    Field w (fun i (z : X × E) => v i (z.1,act (g i) z.2) + move (g i) z.2) := by
  have ho : Field w (fun i => move (g i)) := ⟨fun _ => smooth_move _,hg⟩
  have hu := ho.pre (ContinuousLinearMap.snd ℝ X E)
  have hv := hu.post (ContinuousLinearMap.inr ℝ X E)
  have ClmSnd (z : X × E) : ContinuousLinearMap.snd ℝ X E z = z.2 := rfl
  have he := (h.compose hv).add hu
  have eq (i : I) (z : X × E) : ((0:X),move (g i) z.2) + z = (z.1,act (g i) z.2) := by
    ext <;> simp [move]
  simpa only [Function.comp_def,Pi.add_apply,ContinuousLinearMap.inr_apply,
    ClmSnd,id_eq,eq] using! he

variable {n : ℕ}

def parameterCut (n : ℕ) : ContDiffBump (0:Param n) := ⟨1,2,by norm_num,by norm_num⟩

lemma parameterCut_one (t : Point n) : parameterCut n t.val = 1 := by
  apply (parameterCut n).one_of_mem_closedBall
  rw [mem_closedBall_zero_iff]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (positive t i)]
  exact (mem_Icc_of_mem_stdSimplex t.property i).2

lemma scalar_cost {f : Param n → ℝ} (hf : ContDiff ℝ ∞ f) :
    CostField w (fun _ (z : Param n × E) => parameterCut n z.1 * f z.1) := by
  let L := ContinuousLinearMap.fst ℝ (Param n) E
  exact CostField.linear ((parameterCut n).contDiff.mul hf)
    (HasCompactSupport.mul_right (parameterCut n).hasCompactSupport)
    (fun _ => L) (Moderate.const w.val (norm_nonneg L))

end HaefligerThurston.ThinArray
