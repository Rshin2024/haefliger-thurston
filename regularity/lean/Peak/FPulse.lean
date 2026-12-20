import Peak.FMat
import Peak.RMatrixCore
import Peak.FPulseScalar
import Peak.FPulseTensor

/-! # Uniform control of a masked pulse at two observation maps -/
noncomputable section
namespace Peak.Q

variable {d : Shape} {n : ℕ} {C a L r β K : ℝ} {x : E d} {G : Grid d n}

private theorem clipped_scalar_diff (hG : GridData x r β a L G)
    (ha : 0 < a) (hL : 1 ≤ L) {t : Tone d} (ht : Valid n t)
    {W : Weight d} (hw : ∀ y, |W t.band y| ≤ 1)
    (hl : ∀ y z, |W t.band y - W t.band z| ≤ band n t.band * dist y z)
    (q : Cell d n) (i : Fin d.p) (v w : E d) :
    |scalar G q t i W v - scalar G q t i W w| ≤
      a * (L+3) * min 1 (band n t.band * dist v w) := by
  rcases le_total (band n t.band * dist v w) 1 with h|h
  · rw [min_eq_right h]
    exact scalar_diff hG ha hL ht hw hl q i v w
  rw [min_eq_left h,mul_one]
  have hv := scalar_bound hG ha (t := t) (W := W) hw q i v
  have hw' := scalar_bound hG ha (t := t) (W := W) hw q i w
  refine (abs_sub _ _).trans ((add_le_add hv hw').trans ?_)
  rw [←mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith) ha.le

theorem amp_entry_bound (hm : MatCost d C K) (A : Matrix d)
    (hA : MatOK C A) {θ : E d} (hθ : ‖θ‖ = 1) (l : Ind d) :
    |ampT A θ l| ≤ K := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ l).trans (hm.amp _ _ hA hθ)

theorem amp_entry_diff (hm : MatCost d C K) (A B : Matrix d)
    (hA : MatOK C A) (hB : MatOK C B) {θ : E d} (hθ : ‖θ‖ = 1) (l : Ind d) :
    |ampT A θ l - ampT B θ l| ≤ K * ‖A-B‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (ampT A θ - ampT B θ) l).trans (hm.acl _ _ _ hA hB hθ)


theorem pulse_entry_bound (hm : MatCost d C K) (hG : GridData x r β a L G)
    (ha : 0 < a) {t : Tone d} (ht : Valid n t) {W : Weight d} (hw : ∀ y, |W t.band y| ≤ 1)
    {g : D d} (hg : ctrl C g) (q : Cell d n) (i : Fin d.p) (y : E d) (l : Ind d) :
    |G.pulse q t i g W y l| ≤ a * K := by
  rw [Grid.pulse, abs_mul]
  exact mul_le_mul (scalar_bound hG ha (t := t) (W := W) hw q i _)
    (amp_entry_bound hm _ (hg.matOK y) ht.unit l) (abs_nonneg _) ha.le

/-- The bound depends on the actor and grid constants and the ambient shape.
Its coefficient is independent of level, cell, tone, direction and mask. -/
theorem one_estimates (d : Shape) : OneEstimates d := by
  intro C a L hC ha hL
  obtain ⟨K,hK,hm⟩ := mat_costs d C hC
  let M := (Fintype.card (Ind d) : ℝ) * ((a*K+a*K) * (a*(L+3)*K))
  have hM : 0 < M := by
    have hn : 0 < (Fintype.card (Ind d) : ℝ) := by exact_mod_cast Fintype.card_pos
    have hk := zero_lt_one.trans_le hK
    have hl := zero_lt_one.trans_le hL
    unfold M
    positivity
  refine ⟨M, hM, ?_⟩
  intro n x r β G hG g h hg hh t ht W hw hl q i y
  have hle : a ≤ a * (L+3) := le_mul_of_one_le_right ha.le (by linarith)
  unfold M
  rw [mul_assoc (Fintype.card (Ind d) : ℝ), mul_assoc (a*K+a*K)]
  refine sqdiff_bound _ _
    (pulse_entry_bound hm hG ha ht (W := W) hw hg q i y)
    (pulse_entry_bound hm hG ha ht (W := W) hw hh q i y) ?_
  intro l
  exact pulse_mul_diff (clipped_scalar_diff hG ha hL ht (W := W) hw hl q i _ _)
    (scalar_bound hG ha (t := t) (W := W) hw q i _)
    (amp_entry_bound hm _ (hg.matOK y) ht.unit l)
    (amp_entry_diff hm _ _ (hg.matOK y) (hh.matOK y) ht.unit l) hle

#print axioms one_estimates
end Peak.Q

