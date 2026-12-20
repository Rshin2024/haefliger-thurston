import ThinPlotGlobal
import ThinPlotCore
import ThinArrayBox

/-!
# A joint realization theorem for every thin smooth simplex

After discarding a finite number of slots, an array simplex is the
restriction of actual compactly supported smooth diffeomorphisms on
parameter space times Euclidean space. The common narrow witness is
unchanged. The joint inverse obtains the same estimates automatically.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter AffinePlot Set Metric
open scoped ContDiff

variable {I D P E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a : Weight I} {w : Witness a}

lemma CostField.pre {c : I → E → ℝ} (h : CostField w c) (L : F →L[ℝ] E) :
    CostField w (fun i => c i ∘ L) := by
  refine ⟨fun i => (h.smooth i).comp L.contDiff,?_⟩
  intro n
  obtain ⟨b,hb,he⟩ := h.norm n
  have cost := (Moderate.const w.val (show 0 ≤ (‖L‖+1)^n by positivity)).mul hb
  refine ⟨_,cost,?_⟩
  intro i x k hk
  rw [L.iteratedFDeriv_comp_right (h.smooth i) x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Pi.mul_apply,mul_comm _ (b i)]
  exact mul_le_mul (he i _ k hk)
    ((pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (norm_nonneg _)) hk))
    (by positivity) (he i 0).nonneg

variable [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {n : ℕ} {x : I → Plot (D × P) n}

theorem PlotOver.global (h : PlotOver w x) :
    ∃ (R : ℝ) (G : I → Diff (Param n × D × P)), 0 ≤ R ∧ Both w.val G ∧
      (∀ i, Vertical (G i) ∧ Fixes (closedBall 0 2 ×ˢ box D P (w.val i) R) (G i)) ∧
      ∀ᶠ i in cofinite, ∀ t : Point n, ∀ z : D × P, G i • (t.val,z) = (t.val,(x i).val t • z) := by
  obtain ⟨R,hr,hR⟩ := h.supports
  obtain ⟨u,hu,he⟩ := h.smooth
  obtain ⟨S,c,hs,hc,hS⟩ := thin_cuttable a D P w R hr
  let L := ContinuousLinearMap.fst ℝ (Param n) (D × P)
  let K := ContinuousLinearMap.snd ℝ (Param n) (D × P)
  have ht : CostField w (fun _ => parameterCut n ∘ L) :=
    CostField.linear (parameterCut n).contDiff (parameterCut n).hasCompactSupport
      (fun _ => L) (Moderate.const w.val (norm_nonneg L))
  let f := fun i (z : Param n × D × P) => parameterCut n z.1 • (c i z.2 • u i z)
  have hf : Field w f := (hu.smul (hc.pre K)).smul ht
  let U := fun i => closedBall (0:Param n) 2 ×ˢ box D P (w.val i) S
  have hb (i : I) : U i ⊆ closedBall 0 (max 2 S) := by
    intro z hz
    rw [mem_closedBall_zero_iff,Prod.norm_def]
    exact max_le_max (mem_closedBall_zero_iff.mp hz.1)
      (mem_closedBall_zero_iff.mp (box_ball (w.nonneg i) hs hz.2))
  have hzero : ∀ᶠ i in cofinite, ∀ z ∉ U i, f i z = 0 := by
    filter_upwards [hS] with i hi
    intro z hz
    by_cases h₁ : z.1 ∈ closedBall (0:Param n) 2
    · have h₂ : c i z.2 = 0 := hi.2.1 _ (fun e => hz ⟨h₁,e⟩)
      simp only [f,h₂,zero_smul,smul_zero]
    · have h₂ : parameterCut n z.1 = 0 :=
        (parameterCut n).zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr h₁)).le
      simp only [f,h₂,zero_smul]
  obtain ⟨G,hG,hg,hf'⟩ := hf.bundle hb hzero
  refine ⟨S,G,hs,hG,hg,?_⟩
  filter_upwards [he,hS,hf'] with i hi hj hk
  intro t z
  rw [hk]
  have e : c i z • u i (t.val,z) = move ((x i).val t) z := by
    rw [hi]
    by_cases hz : z ∈ box D P (w.val i) R
    · rw [hj.1 z hz,one_smul]
    · have e : move ((x i).val t) z = 0 := sub_eq_zero.mpr (hR i t _ hz)
      rw [e,smul_zero]
  simp only [f,parameterCut_one,one_smul,e,move_apply,add_sub_cancel]

end HaefligerThurston.ThinArray
