import Gap.WActCons
import Gap.WScalar
import Gap.WPartSlice

/-! The product average and the average with one free coordinate are
continuous. Each transformed coordinate lies in the fixed interval, and
the free coordinate lies in the projection of the original support. -/

noncomputable section
namespace Gap.W
open Metric

variable {δ e : ℝ} (S : ScalarData δ e) {n : ℕ}

lemma trf_cont {f : X n → ℝ} (hf : Continuous f) :
    Continuous (trf S n f) := by
  unfold trf
  apply continuous_finsetSum
  intro i _
  apply Continuous.mul
  · exact continuous_finsetProd _ fun j _ => (cf_cont S (i j)).comp (continuous_apply j)
  · exact hf.comp (continuous_pi fun j => (raw_cont (S.A (i j))).comp (continuous_apply j))

lemma trf_off (f : X n → ℝ) {x : X n} (hx : x ∉ closedBall (0 : X n) 3) :
    trf S n f x = 0 := by
  have h : ∃ j, 3 ≤ |x j| := by
    by_contra! hn
    apply hx
    rw [mem_closedBall_zero_iff]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 3)).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact (hn i).le
  obtain ⟨j,hj⟩ := h
  unfold trf
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (cf_off S (i j) hj), zero_mul]

lemma trf_compact (f : X n → ℝ) : HasCompactSupport (trf S n f) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : X n) 3) fun _ hx => trf_off S f hx

variable {f : X (n+1) → ℝ}

lemma rest_cont (hf : Continuous f) : Continuous (Function.uncurry (rest S f)) := by
  unfold Function.uncurry rest trf
  apply continuous_finsetSum
  intro i _
  apply Continuous.mul
  · exact continuous_finsetProd _ fun j _ =>
      (cf_cont S (i j)).comp ((continuous_apply j).comp continuous_snd)
  · exact (f_cont_pair hf).comp (continuous_fst.prodMk
      (continuous_pi fun j =>
        (raw_cont (S.A (i j))).comp ((continuous_apply j).comp continuous_snd)))

lemma rest_cont_left (hf : Continuous f) (y : X n) :
    Continuous (fun t => rest S f t y) := by
  unfold rest trf
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (f_cont_left hf (fun j => raw (S.A (i j)) (y j)))

lemma rest_cont_right (hf : Continuous f) (t : ℝ) :
    Continuous (rest S f t) :=
  trf_cont S (f_cont_right hf t)

private lemma rest_left_off (f : X (n+1) → ℝ) {t : ℝ}
    (ht : t ∉ (fun x : X (n+1) => x 0) '' tsupport f) (y : X n) :
    rest S f t y = 0 := by
  have hz (z : X n) : f (Fin.cons t z) = 0 := by
    by_contra h
    exact ht ⟨Fin.cons t z, subset_tsupport _ h, rfl⟩
  simp [rest, trf, hz]

lemma rest_compact (hfc : HasCompactSupport f) :
    HasCompactSupport (Function.uncurry (rest S f)) := by
  apply HasCompactSupport.intro ((hfc.isCompact.image (continuous_apply 0)).prod
    (isCompact_closedBall (0 : X n) 3))
  intro p hp
  by_cases h : p.1 ∈ (fun x : X (n+1) => x 0) '' tsupport f
  · exact trf_off S (fun z => f (Fin.cons p.1 z)) (fun h' => hp ⟨h,h'⟩)
  · exact rest_left_off S f h p.2

lemma rest_compact_left (hfc : HasCompactSupport f) (y : X n) :
    HasCompactSupport (fun t => rest S f t y) :=
  HasCompactSupport.intro (hfc.isCompact.image (continuous_apply 0)) fun _ ht =>
    rest_left_off S f ht y

lemma rest_compact_right (f : X (n+1) → ℝ) (t : ℝ) :
    HasCompactSupport (rest S f t) :=
  trf_compact S (fun z => f (Fin.cons t z))

end Gap.W
