import FactorUniformExpansion

/-!
# Uniform bounds on the fixed finite set of starting orders

The support here has radius two. Averaging the ray estimate over a
ball centered at norm six gives a convenient embedding constant.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry.Data
open MeasureTheory Set Metric Coordinates Jets
open scoped ContDiff

variable {I : Type*} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]

def SmallJet (q : ℕ) (g : Space I → Space I) (E : ℝ) :=
  ∀ k ≤ q, ∀ x, ‖components I g k x‖ ≤ E

omit [DecidableEq I] in
lemma array_le {r : ℕ} {u : Level I r} {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ t, ‖u t‖ ≤ A) : ‖u‖ ≤ Real.sqrt (Fintype.card (Fin r → I)) * A := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,Real.sq_sqrt (by positivity)]
  apply (Finset.sum_le_sum (fun t _ => pow_le_pow_left₀ (norm_nonneg _) (h t) 2)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

lemma op_to_array {g : Space I → Space I} (hg : ContDiff ℝ ∞ g) (r : ℕ) (x : Space I) :
    ‖components I g r x‖ ≤ Real.sqrt (Fintype.card (Fin r → I)) * ‖iteratedFDeriv ℝ r g x‖ := by
  apply array_le (norm_nonneg _)
  intro t
  rw [components_apply hg]
  exact Partitions.inner_direction _ _ _ (fun i => (axes_norm t i).le)

lemma array_to_op {g : Space I → Space I} (hg : ContDiff ℝ ∞ g) (r : ℕ) (x : Space I) :
    ‖iteratedFDeriv ℝ r g x‖ ≤ ‖components I g r x‖ := by
  rw [components_eq hg]
  exact operator_le _ _

lemma low_cutoff {ψ : Space I → ℝ} (hs : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Space I → Space I, ContDiff ℝ ∞ g →
      ∀ E, 0 ≤ E → SmallJet q g E → ∀ k ≤ q, ∀ x, ‖iteratedFDeriv ℝ k (ψ • g) x‖ ≤ C*E := by
  choose b hn hb using fun k => coeffs hs hk k
  let L := fun k => ∑ j ∈ Finset.range (k+1), b k j
  have hl (k) : 0 ≤ L k := Finset.sum_nonneg fun j _ => hn k j
  refine ⟨∑ k ∈ Finset.range (q+1), L k,Finset.sum_nonneg fun i _ => hl i,?_⟩
  intro g hg E he h k hk x
  apply (cutoff_point hs hg (hb k) x).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := L) (fun i _ => hl i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) he)
  unfold L
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h _ (by omega) x) (hn k i)

variable [Nonempty I]

lemma low_component (k : ℕ) (hk : k ≤ bottom I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Space I → Space I,
      ContDiff ℝ ∞ g → (∀ x, 2 < ‖x‖ → g x = 0) →
      ∀ x, ‖components I g k x‖ ≤ C * budget μ (bottom I) g := by
  let B := closedBall (0:Space I) 2
  have hB : IsCompact B := isCompact_closedBall .. 
  obtain ⟨w,hw⟩ := exists_norm_eq (Space I) (by norm_num : (0:ℝ) ≤ 6)
  let K := closedBall w 1
  have hK : IsCompact K := isCompact_closedBall w 1
  have hp : 0 < μ.real K :=
    ENNReal.toReal_pos (measure_closedBall_pos μ w zero_lt_one).ne' hK.measure_lt_top.ne
  let m := bottom I - 1
  have hm : Module.finrank ℝ (Space I) ≤ 2*m := by
    rw [finrank_euclideanSpace]
    unfold m bottom; omega
  let A := rayCost (curry I) 7 k m
  have ha : 0 ≤ A := rayCost_nn ..
  refine ⟨Real.sqrt (A/μ.real K), Real.sqrt_nonneg _, ?_⟩
  intro g hg hs x
  have hs' : ∀ y ∉ B, g y = 0 := fun y hy => hs y (by simpa [B] using hy)
  let h := lift hB.isClosed hg hs'
  let j := k+(m+1)
  have hj : j ≤ max (bottom I) (2*bottom I) := by
    unfold j m; unfold bottom at hk ⊢; omega
  have hh : homogeneous μ hB j h ≤ budget μ (bottom I) g := by
    rw [← orderNorm_field μ hB]
    exact order_le_total μ hj g
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _))
  change ‖h.val k x‖ ≤ _
  have hn := apply_nonneg (homogeneous μ (D := curry I) hB j) h
  by_cases hx : x ∈ B
  swap
  · rw [supported h _ _ hx, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hn
  have hc : Continuous (fun z => ‖h.val j z‖^2) := by fun_prop
  have hsup : HasCompactSupport (fun z => ‖h.val j z‖^2) :=
    (compact_component hB h j).comp_left (g := fun y => ‖y‖^2) (by simp)
  have he : μ.real K * ‖h.val k x‖^2 ≤ A * ∫ z, ‖h.val j z‖^2 ∂μ := by
    apply Ray.average μ x hm hK hc hsup (fun _ => sq_nonneg _) ha
    intro v hv
    have hvw : ‖v-w‖ ≤ 1 := by rwa [← dist_eq_norm, ← mem_closedBall]
    have hv₁ : ‖v‖ ≤ 7 := by linarith [norm_sub_norm_le v w]
    have hv₂ : 5 ≤ ‖v‖ := by
      rw [norm_sub_rev] at hvw
      linarith [norm_sub_norm_le w v]
    have hout : x+v ∉ B := by
      intro hsum
      have hu : ‖x+v‖ ≤ 2 := mem_closedBall_zero_iff.mp hsum
      have ht : ‖x‖ ≤ 2 := mem_closedBall_zero_iff.mp hx
      have htri := norm_sub_le (x+v) x
      rw [add_sub_cancel_left] at htri
      linarith
    exact ray_bound h k m hv₁ hout
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hn)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), homogeneous_sq, div_mul_eq_mul_div,
    le_div_iff₀ hp, mul_comm]
  exact he

theorem low_uniform :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : Space I → Space I,
      ContDiff ℝ ∞ g → (∀ x, 2 < ‖x‖ → g x = 0) →
      SmallJet (bottom I) g (C * budget μ (bottom I) g) := by
  classical
  choose! c hc h using fun i hi => low_component μ i hi
  let s := Finset.range (bottom I + 1)
  have hn (i) (hi : i ∈ s) := hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  refine ⟨1 + ∑ i ∈ s, c i, le_add_of_nonneg_right (Finset.sum_nonneg hn), ?_⟩
  intro g hg hs i hi x
  exact (h i hi g hg hs x).trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
      (le_add_of_nonneg_left zero_le_one)) (total_nn ..))

end HaefligerThurston.Factor.Geometry.Data
