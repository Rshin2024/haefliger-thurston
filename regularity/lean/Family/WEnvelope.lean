import Family.WBounds
import Family.CMatProof
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Uniform bounds and compact supports for all sampled probe integrands. -/

noncomputable section
namespace HTFamily
open Metric MeasureTheory
open scoped NNReal

variable {d n : ℕ} {C K r β a L : ℝ} {x : E d}
    {G : Grid d n} {z : Cell d n → Tone d}

private lemma env_sum_bound (hG : GridData x r β a L G) (y : E d)
    {B : ℝ} (hB : 0 ≤ B) (v : Cell d n → ℝ)
    (hz : ∀ i, G.bump i y = 0 → v i = 0) (hb : ∀ i, |v i| ≤ B) :
    |∑ i, v i| ≤ B := by
  by_cases h : ∃ i, G.bump i y ≠ 0
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i]
    · exact hb i
    · intro j _ hj
      apply hz
      by_contra hn
      exact Set.disjoint_left.mp (hG.sep hj) (subset_tsupport _ hn) (subset_tsupport _ hi)
    · simp
  · push Not at h
    rw [Finset.sum_eq_zero (fun j _ => hz j (h j)), abs_zero]
    exact hB

private lemma env_eval_cont (t : Tone d) (i : Fin 2) : Continuous (t.eval i) := by
  unfold Tone.eval
  by_cases h : i = t.color
  · simp only [h, ↓reduceIte]
    fun_prop
  · simp only [h, ↓reduceIte]
    exact continuous_const

private lemma env_coeff (hG : GridData x r β a L G) (ha : 0 < a)
    (j : Cell d n) (t : Tone d) (i : Fin 2) (y : E d) :
    |G.amp * G.bump j y * t.eval i y| ≤ a := by
  have he : |t.eval i y| ≤ 1 := by
    unfold Tone.eval
    split
    · exact Real.abs_cos_le_one _
    · simp
  rw [hG.amp, abs_mul, abs_mul, abs_of_pos ha]
  exact (mul_le_of_le_one_right (mul_nonneg ha.le (abs_nonneg _)) he).trans
    (mul_le_of_le_one_right ha.le (hG.le j y))

private lemma env_wave_cont (hG : GridData x r β a L G) (z : Cell d n → Tone d)
    (i : Fin 2) : Continuous (G.wave z i) := by
  unfold Grid.wave
  exact continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (hG.reg j).continuous).mul (env_eval_cont (z j) i)

private lemma env_wave_bound (hG : GridData x r β a L G) (ha : 0 < a)
    (z : Cell d n → Tone d) (i : Fin 2) (y : E d) : |G.wave z i y| ≤ a := by
  unfold Grid.wave
  refine env_sum_bound hG y ha.le _ ?_ (fun j => env_coeff hG ha j (z j) i y)
  intro j hj
  simp [hj]

private lemma env_bump_off (hG : GridData x r β a L G) (j : Cell d n)
    (y : E d) (hy : ‖x‖ + r < ‖y‖) : G.bump j y = 0 := by
  by_contra hn
  have ht := mem_closedBall.mp (hG.loc j (subset_tsupport _ hn))
  rw [dist_eq_norm] at ht
  linarith only [ht, hy, norm_sub_norm_le y x]

private lemma env_wave_off (hG : GridData x r β a L G) (z : Cell d n → Tone d)
    (i : Fin 2) (y : E d) (hy : ‖x‖ + r < ‖y‖) : G.wave z i y = 0 := by
  unfold Grid.wave
  exact Finset.sum_eq_zero fun j _ => by simp [env_bump_off hG j y hy]

private lemma env_tensor_eq (G : Grid d n) (z : Cell d n → Tone d) (i : Fin 2)
    (g : D d) (y : E d) (l : Ind d) :
    G.tensor z i g y l =
      ∑ j, G.amp * G.bump j (g y) * (z j).eval i (g y) *
        ampT (fderiv ℝ (g : E d → E d) y) (z j).θ l := by
  unfold Grid.tensor ampT jac
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [NeZero d]

private lemma env_amp_cont (hc : 1 ≤ C) (hk : 1 ≤ K) (hm : MatCost d C K)
    {g : D d} (hg : ctrl C g) {θ : E d} (hθ : ‖θ‖ = 1) :
    Continuous (fun y => ampT (fderiv ℝ (g : E d → E d) y) θ) := by
  let B : ℝ≥0 := ⟨K*C, mul_nonneg (zero_le_one.trans hk) (zero_le_one.trans hc)⟩
  have hl : LipschitzWith B (fun y => ampT (fderiv ℝ (g : E d → E d) y) θ) := by
    apply LipschitzWith.of_dist_le_mul
    intro y y'
    rw [dist_eq_norm]
    refine (hm.acl _ _ _ (hg.matOK y) (hg.matOK y') hθ).trans ?_
    change _ ≤ K * C * dist y y'
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg.fderiv_lip y y') (zero_le_one.trans hk)
  exact hl.continuous

private lemma env_tensor_cont (hG : GridData x r β a L G) (hc : 1 ≤ C)
    (hk : 1 ≤ K) (hm : MatCost d C K) (hz : ∀ j, Valid n (z j))
    {g : D d} (hg : ctrl C g) (i : Fin 2) : Continuous (G.tensor z i g) := by
  apply continuous_pi
  intro l
  simp_rw [env_tensor_eq]
  apply continuous_finsetSum
  intro j _
  have hgc := hg.1.regular.continuous
  exact ((continuous_const.mul ((hG.reg j).continuous.comp hgc)).mul
    ((env_eval_cont (z j) i).comp hgc)).mul
      ((continuous_apply l).comp (env_amp_cont hc hk hm hg (hz j).unit))

private lemma env_tensor_bound (hG : GridData x r β a L G) (ha : 0 < a)
    (hk : 1 ≤ K) (hm : MatCost d C K) (hz : ∀ j, Valid n (z j))
    {g : D d} (hg : ctrl C g) (i : Fin 2) (y : E d) : ‖G.tensor z i g y‖ ≤ a*K := by
  have hK := zero_le_one.trans hk
  have hn := mul_nonneg ha.le hK
  apply (pi_norm_le_iff_of_nonneg hn).mpr
  intro l
  rw [Real.norm_eq_abs, env_tensor_eq]
  refine env_sum_bound hG (g y) hn _ ?_ ?_
  · intro j hj
    simp [hj]
  · intro j
    rw [abs_mul]
    apply mul_le_mul (env_coeff hG ha j (z j) i (g y)) _ (abs_nonneg _) ha.le
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ l).trans (hm.amp _ _ (hg.matOK y) (hz j).unit)

omit [NeZero d] in
private lemma env_radius {g : D d} (hg : ctrl C g)
    {y : E d} (hy : waveRadius x r C < ‖y‖) : ‖x‖+r < ‖g y‖ := by
  have hs : ‖g y - y‖ ≤ C := (hg.1.size y).value
  have ht := norm_sub_norm_le y (g y)
  rw [norm_sub_rev] at ht
  unfold waveRadius at hy
  linarith only [hy, hs, ht]

omit [NeZero d] in
private lemma env_tensor_off (hG : GridData x r β a L G) (z : Cell d n → Tone d)
    {g : D d} (hg : ctrl C g) (i : Fin 2) (y : E d)
    (hy : waveRadius x r C < ‖y‖) : G.tensor z i g y = 0 := by
  funext l
  rw [env_tensor_eq]
  exact Finset.sum_eq_zero fun j _ => by simp [env_bump_off hG j _ (env_radius hg hy)]

omit [NeZero d] in
private lemma env_center_off (hG : GridData x r β a L G) (hc : 1 ≤ C)
    (k : ObsKind d) (y : E d) (hy : waveRadius x r C < ‖y‖) :
    centerPt G k y = 0 := by
  have ht : ‖x‖+r < ‖y‖ := by unfold waveRadius at hy; linarith
  cases k <;> simp [centerPt, env_bump_off hG _ y ht]

omit [NeZero d] in
private lemma env_pt_off (hG : GridData x r β a L G) (hc : 1 ≤ C)
    (p : ProbeCfg d C) (z : Cell d n → Tone d) (k : ObsKind d) (y : E d)
    (hy : waveRadius x r C < ‖y‖) : pt p k G z y = 0 := by
  have ht : ‖x‖+r < ‖y‖ := by unfold waveRadius at hy; linarith
  have hg (i) := env_tensor_off hG z p.cg i y hy
  have hw := env_wave_off hG z 0 _ (env_radius p.cg hy)
  cases k <;> simp [pt, dot, hg, hw, env_wave_off hG z 0 _ ht]

omit [NeZero d] in
private lemma env_center_cont (hG : GridData x r β a L G) (k : ObsKind d) :
    Continuous (centerPt G k) := by
  cases k with
  | gram _ _ => exact continuous_const
  | weak _ _ => exact continuous_const
  | mass =>
    unfold centerPt
    exact continuous_const.mul (continuous_finsetSum _ fun i _ => (hG.reg i).continuous.pow 2)

omit [NeZero d] in
private lemma env_half_cont (hG : GridData x r β a L G) (z : Cell d n → Tone d)
    {g : D d} (hg : ctrl C g) :
    Continuous (fun y => Real.sqrt (jac g y) * G.wave z 0 (g y)) := by
  have hj : Continuous (jac g) :=
    ContinuousLinearMap.continuous_det.comp (hg.1.regular.continuous_fderiv (by simp))
  exact (Real.continuous_sqrt.comp hj).mul
    ((env_wave_cont hG z 0).comp hg.1.regular.continuous)

private lemma env_pt_cont (hG : GridData x r β a L G) (hc : 1 ≤ C)
    (hk : 1 ≤ K) (hm : MatCost d C K) (p : ProbeCfg d C) (hz : ∀ j, Valid n (z j))
    (k : ObsKind d) : Continuous (pt p k G z) := by
  have hw : Continuous p.w := by
    let B : ℝ≥0 := ⟨C, zero_le_one.trans hc⟩
    have hl : LipschitzWith B p.w := by
      apply LipschitzWith.of_dist_le_mul
      intro y y'
      rw [Real.dist_eq]
      exact p.lw y y'
    exact hl.continuous
  have hg := env_tensor_cont hG hc hk hm hz p.cg
  have hh := env_tensor_cont hG hc hk hm hz p.ch
  cases k with
  | gram i j =>
    have hd : Continuous (fun y => dot (G.tensor z i p.g y) (G.tensor z j p.h y)) := by
      unfold dot
      exact continuous_finsetSum _ fun l _ =>
        ((continuous_apply l).comp (hg i)).mul ((continuous_apply l).comp (hh j))
    unfold pt
    apply (hw.mul hd).sub
    by_cases he : i = j
    · simp only [he, ↓reduceIte]
      exact (hw.mul (env_half_cont hG z p.cg)).mul (env_half_cont hG z p.ch)
    · simp only [he, ↓reduceIte]
      exact continuous_const
  | weak i l => exact hw.mul ((continuous_apply l).comp (hg i))
  | mass => exact (env_wave_cont hG z 0).pow 2

omit [NeZero d] in
private lemma env_dot_bound {s : ℝ} {A B : Tensor d}
    (ha : ‖A‖ ≤ s) (hb : ‖B‖ ≤ s) :
    |dot A B| ≤ (Fintype.card (Ind d) : ℝ) * (s*s) := by
  unfold dot
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Ind d, s*s := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact mul_le_mul ((norm_le_pi_norm A i).trans ha) ((norm_le_pi_norm B i).trans hb)
        (norm_nonneg _) ((norm_nonneg A).trans ha)
    _ = _ := by simp

private lemma env_half_bound (hG : GridData x r β a L G) (ha : 0 < a)
    (hm : MatCost d C K) (z : Cell d n → Tone d) {g : D d} (hg : ctrl C g)
    (y : E d) : |Real.sqrt (jac g y) * G.wave z 0 (g y)| ≤ a*K := by
  rw [mul_comm, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (env_wave_bound hG ha z 0 (g y)) (hm.root _ (hg.matOK _))
    (Real.sqrt_nonneg _) ha.le

omit [NeZero d] in
private lemma env_integrable {R : ℝ} {f : Scalar d} (hf : Continuous f)
    (ho : ∀ y, R < ‖y‖ → f y = 0) : Integrable f := by
  apply hf.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0:E d) R)
  intro y hy
  exact ho y (lt_of_not_ge (fun h => hy (mem_closedBall_zero_iff.mpr h)))

/-- The pointwise constants are independent of the grid size and of the particular draw. -/
theorem envelope (hm : MatCosts d) : Envelope d := by
  intro C a hc ha
  obtain ⟨K,hk,H⟩ := hm C hc
  let M := a*K
  let gram := C * ((Fintype.card (Ind d) : ℝ) * (M*M)) + C*M*M
  let b := max (max 1 M) (max gram (max (C*M) (a^2)))
  have hb : 1 ≤ b := (le_max_left ..).trans (le_max_left ..)
  have ht : M ≤ b := (le_max_right ..).trans (le_max_left ..)
  have hg : gram ≤ b := (le_max_left ..).trans (le_max_right ..)
  have hw : max (C*M) (a^2) ≤ b := (le_max_right ..).trans (le_max_right ..)
  have hC := zero_le_one.trans hc
  have hM : 0 ≤ M := mul_nonneg ha.le (zero_le_one.trans hk)
  refine ⟨b, hb, ?_⟩
  intro x r β L n G _ hG p z hz
  have ts := env_tensor_bound hG ha hk H hz p.cg
  have th := env_tensor_bound hG ha hk H hz p.ch
  have pc := env_pt_cont hG hc hk H p hz
  have po := env_pt_off hG hc p z
  have co := env_center_off hG hc
  refine ⟨env_wave_cont hG z, env_tensor_cont hG hc hk H hz p.cg,
    env_wave_bound hG ha z, fun i y => (ts i y).trans ht, env_wave_off hG z,
    env_tensor_off hG z p.cg, pc, ?_, po,
    fun k => env_integrable (pc k) (po k),
    fun k => env_integrable (env_center_cont hG k) (co k), co⟩
  intro k y
  cases k with
  | gram i j =>
    apply le_trans _ hg
    unfold gram pt
    apply le_trans (abs_sub _ _)
    apply add_le_add
    · rw [abs_mul]
      exact mul_le_mul (p.cw y) (env_dot_bound (ts i y) (th j y)) (abs_nonneg _) hC
    · split
      · rw [abs_mul, abs_mul]
        exact mul_le_mul
          (mul_le_mul (p.cw y) (env_half_bound hG ha H z p.cg y) (abs_nonneg _) hC)
          (env_half_bound hG ha H z p.ch y) (abs_nonneg _) (mul_nonneg hC hM)
      · rw [abs_zero]
        exact mul_nonneg (mul_nonneg hC hM) hM
  | weak i l =>
    apply le_trans _ ((le_max_left ..).trans hw)
    unfold pt
    rw [abs_mul]
    apply mul_le_mul (p.cw y) _ (abs_nonneg _) hC
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ l).trans (ts i y)
  | mass =>
    apply le_trans _ ((le_max_right ..).trans hw)
    unfold pt
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (env_wave_bound hG ha z 0 y) _

end HTFamily
